import Lax641446.WriterBounds

namespace Lax641446Proofs.WriterBounds
open Lax641446.GapReduction Lax641446.CompiledInstances Lax641446.Clusters
open Turing

private def pushes {K L S : Type} {Γ : K → Type} : TM2.Stmt Γ L S → ℕ
  | .push _ _ q => pushes q+1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ | .halt => 0

private theorem aux {K L S : Type} {Γ : K → Type} [DecidableEq K] (q : TM2.Stmt Γ L S)
    (v : S) (s : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v s).stk k).length ≤ (s k).length+pushes q := by
  induction q generalizing v s with
  | push j f q ih =>
    have bound := ih v (Function.update s j (f v::s j))
    by_cases eq : k = j
    · subst k; simpa [pushes,TM2.stepAux,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound
    · simp [eq,Function.update_of_ne,pushes,TM2.stepAux] at bound ⊢
      omega
  | peek j f q ih => exact ih ..
  | load f q ih => exact ih ..
  | pop j f q ih =>
    have bound := ih (f v (s j).head?) (Function.update s j (s j).tail)
    by_cases eq : k = j
    · subst k
      simp only [Function.update_self,List.length_tail] at bound
      change _ ≤ _+pushes q
      exact bound.trans (Nat.add_le_add_right (Nat.sub_le _ _) _)
    · simpa [TM2.stepAux,pushes,Function.update_of_ne eq] using bound
  | branch f q r iq ir =>
    cases e : f v <;> simp only [TM2.stepAux,e,cond_false,cond_true,pushes]
    · exact (ir v s).trans (Nat.add_le_add_left (le_max_right ..) _)
    · exact (iq v s).trans (Nat.add_le_add_left (le_max_left ..) _)
  | goto | halt => simp [TM2.stepAux,pushes]

private def growth (tm : FinTM2) : ℕ := @Finset.sup _ _ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => pushes (tm.m l))

private theorem step_bound (tm : FinTM2) {c d : tm.Cfg} (move : tm.step c = some d) (k : tm.K) :
    (d.stk k).length ≤ (c.stk k).length+growth tm := by
  let _ := tm.ΛFin
  obtain ⟨l,v,s⟩ := c
  cases l with
  | none => cases move
  | some l =>
    have eq : TM2.stepAux (tm.m l) v s = d := Option.some.inj move
    subst d
    exact (aux (tm.m l) v s k).trans (Nat.add_le_add_left (Finset.le_sup (s := Finset.univ) (f := fun l => pushes (tm.m l)) (Finset.mem_univ l)) _)

private theorem run_bound (tm : FinTM2) (n : ℕ) (c d : tm.Cfg)
    (run : (flip bind tm.step)^[n] (some c) = some d) (k : tm.K) :
    (d.stk k).length ≤ (c.stk k).length+n*growth tm := by
  induction n generalizing d with
  | zero => cases run; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at run
    cases eq : (flip bind tm.step)^[n] (some c) with
    | none => rw [eq] at run; cases run
    | some old =>
      rw [eq] at run
      have s := step_bound tm (d := d) (c := old) run k
      have o := ih old eq
      rw [Nat.succ_mul]
      omega

/--
---
conclusion: Lax641446.WriterBounds.length
---
Count the maximum number of push instructions along a single branch
and take the maximum over all labels. In each transition a stack grows
by at most that constant. Iterate from the initial configuration to
the output stack to bound the output length by the input length plus
the constant times the polynomial time bound.
-/
theorem length {A B : Type} (a : A → BitString) (b : B → BitString) (f : A → B) (time : Polytime a b f) :
    ∃ p : Polynomial ℕ, ∀ x, (b (f x)).length ≤ p.eval (a x).length := by
  obtain ⟨T,_⟩ := time
  refine ⟨Polynomial.X + T.time*Polynomial.C (growth T.tm),?_⟩
  intro x
  let z := (a x).map T.inputAlphabet.symm
  let y := (b (f x)).map T.outputAlphabet.symm
  have run := T.outputsFun x
  have h := run_bound T.tm run.steps (initList T.tm z) (haltList T.tm y) run.evals_in_steps T.tm.k₁
  have out : ((haltList T.tm y).stk T.tm.k₁).length = y.length := by simp [haltList]
  have initbound (k : T.tm.K) : ((initList T.tm z).stk k).length ≤ z.length := by
    by_cases e : k = T.tm.k₀
    · subst k; simp [initList]
    · simp [initList,e]
  have inp := initbound T.tm.k₁
  rw [out] at h
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
  simpa [z,y] using h.trans (Nat.add_le_add inp (Nat.mul_le_mul_right _ run.steps_le_m))

private theorem flat_lower {A B : Type} (l : List A) (f : A → List B) (r : ℕ)
    (each : ∀ a ∈ l, r ≤ (f a).length) : l.length*r ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,Nat.succ_mul,List.flatMap_cons,List.length_append]
    have rest := ih (fun i hi => each i (List.mem_cons_of_mem _ hi))
    have one := each a (List.mem_cons_self ..)
    omega

private theorem flat_entry {A B : Type} (l : List A) (f : A → List B) (x : A) (inside : x ∈ l) :
    (f x).length ≤ (l.flatMap f).length := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem inside
  simp
  omega

/--
---
conclusion: Lax641446.WriterBounds.instance_size
---
Each ordered vertex pair contributes a nonempty rational encoding.
The self-delimited matrix therefore contains at least the square of
the order in bits. Each particular capacity and the threshold are
also subwords of the output. Doubling its length bound covers all
four requirements of the explicit instance bound.
-/
theorem instance_size (R : Formula → Instance) (time : Polytime encodeFormula encodeInstance R) :
    ∃ p, OutputBound R p := by
  obtain ⟨p,len⟩ := Lax641446.WriterBounds.length encodeFormula encodeInstance R time
  refine ⟨p+p,?_⟩
  intro F
  let I := R F
  let G := I.graph
  let ids := List.finRange G.n
  let row (i : Fin G.n) := ids.flatMap (fun j => encodeRat (G.capacity i j))
  have nonempty (i j : Fin G.n) : 1 ≤ (encodeRat (G.capacity i j)).length := by simp [encodeRat]
  have count (i : Fin G.n) : G.n ≤ (row i).length := by simpa [row,ids] using flat_lower ids _ 1 (fun j _ => nonempty i j)
  have square : G.n^2 ≤ (ids.flatMap row).length := by simpa [ids,pow_two] using flat_lower ids row G.n (fun i _ => count i)
  have matrix : (ids.flatMap row).length ≤ (encodeInstance I).length := by
    simp only [encodeInstance,encodeGraph,block,ids,row,G,List.length_append,List.length_replicate,List.length_cons]
    omega
  have entry (i j : Fin G.n) : (encodeRat (G.capacity i j)).length ≤ (encodeInstance I).length :=
    ((flat_entry ids _ j (List.mem_finRange j)).trans (flat_entry ids row i (List.mem_finRange i))).trans matrix
  have thresh : (encodeRat I.threshold).length ≤ (encodeInstance I).length := by simp [encodeInstance]
  have size := square.trans matrix
  have order : G.n ≤ G.n^2 := by simpa [pow_two] using Nat.le_mul_self G.n
  have total : (encodeInstance I).length ≤ p.eval (formulaSize F) := len F
  simp only [Polynomial.eval_add]
  have doubled : (encodeInstance I).length ≤ p.eval (formulaSize F)+p.eval (formulaSize F) := total.trans (Nat.le_add_right ..)
  exact ⟨Nat.add_le_add ((order.trans size).trans total) (size.trans total),fun i j => (entry i j).trans doubled,thresh.trans doubled,doubled⟩

/--
---
conclusion: Lax641446.WriterBounds.writers
---
Use the graph and thresholded-instance machines. Apply the encoded
output bound to each choice of the fixed weights and threshold.
-/
theorem writers (K : Formula → Core)
    (graphs : ∀ a b c : ℚ≥0, Polytime encodeFormula encodeGraph (fun F => graphAt (K F) a b c))
    (instances : ∀ (a b c : ℚ≥0) (t : ℚ) (ht : 0 < t), Polytime encodeFormula encodeInstance (fun F => instanceAt (K F) a b c t ht)) : Writers K :=
  ⟨graphs,fun a b c t ht => ⟨instances a b c t ht,Lax641446.WriterBounds.instance_size _ (instances a b c t ht)⟩⟩

end Lax641446Proofs.WriterBounds
