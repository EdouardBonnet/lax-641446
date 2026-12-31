import Lax641446.SpanWriters
import Lax641446Proofs.ImageNumbering
import Lax641446Proofs.FieldLoops

namespace Lax641446Proofs.SpanWriters
open Lax641446.RankWalk Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FieldLoops
open Lax641446.SpanWriters Lax641446.ImageNumbering
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.FieldLoops
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {q : ℕ}

theorem positive (e : Fin q ≃ K) : 0<q := (e.symm 0).isLt.bot_lt

theorem coefficients (e : Fin q ≃ K) (m : ℕ) (c : Fin m → K) :
    ∃ x : Fin (q^m), ∀ t : Fin m, digit e x t=c t := by
  let v := fun t : Fin m => e.symm (c t)
  let x := finFunctionFinEquiv v
  refine ⟨x,fun t => ?_⟩
  rw [digit,dif_pos (positive e)]
  change e (finFunctionFinEquiv.symm x t)=_
  rw [show finFunctionFinEquiv.symm x=v from finFunctionFinEquiv.symm_apply_apply v]
  exact e.apply_symm_apply _

def combination (e : Fin q ≃ K) (d m : ℕ) (p : ℕ → ℕ → K) (x : Fin (q^m)) :
    span (fun t : Fin m => fun i : Fin d => p t i) :=
  ⟨fun i j => cell e m p x i j,by
    apply (Submodule.mem_span_range_iff_exists_fun K).mpr
    refine ⟨fun t => digit e x t,?_⟩
    funext i j
    simp [cell,Finset.sum_range,Finset.sum_apply,outer]⟩

theorem onto (e : Fin q ≃ K) (d m : ℕ) (p : ℕ → ℕ → K) :
    Function.Surjective (combination e d m p) := by
  intro A
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp A.property
  obtain ⟨x,hx⟩ := coefficients e m c
  refine ⟨x,Subtype.ext ?_⟩
  rw [←hc]
  funext i j
  simp [combination,cell,Finset.sum_range,Finset.sum_apply,outer,hx]

theorem test_iff (e : Fin q ≃ K) (d m : ℕ) (p : ℕ → ℕ → K) (x : Fin (q^m))
    (A : span (fun t : Fin m => fun i : Fin d => p t i)) (M : ℕ → ℕ → K)
    (read : ∀ i j : Fin d, A.val i j=M i j) :
    hit e d m p M x ↔ combination e d m p x=A := by
  constructor
  · intro h
    apply Subtype.ext
    funext i j
    exact (h i i.isLt j j.isLt).trans (read i j).symm
  · rintro rfl i hi j hj
    exact read ⟨i,hi⟩ ⟨j,hj⟩

/--
---
conclusion: Lax641446.SpanWriters.numbering
---
Every matrix in the span is a linear combination of the outer
products. The base-q digits enumerate all such coefficient vectors.
Entrywise comparison tests equality of their images, so numbering
first occurrences gives an equivalence on the span itself.
-/
theorem numbering (e : Fin q ≃ K) (d m : ℕ) (p : ℕ → ℕ → K) :
    let u := fun t : Fin m => fun i : Fin d => p t i
    ∃ num : span u ≃ Fin (size e d m p), ∀ (A : span u) (M : ℕ → ℕ → K),
      (∀ i j : Fin d, A.val i j=M i j) → (num A).val = label e d m p M := by
  have cmp (x y : Fin (q^m)) :
      same e d m p x y ↔ combination e d m p x=combination e d m p y :=
    test_iff e d m p x _ (cell e m p y) (fun _ _ => rfl)
  obtain ⟨num,ok⟩ := Lax641446.ImageNumbering.number _ (onto e d m p) _ cmp
  exact ⟨num,fun A M h => ok A _ (fun x => test_iff e d m p x A M h)⟩

def Access (p : Table K) :=
  ∀ ⦃u i j⦄, u∈FP → UnaryFn i → UnaryFn j → Fast (fun z => p (u z) (i z) (j z))

omit [Field K] in
theorem access {e : Fin q ≃ K} {p : Table K} (hp : Reads e p) : Access p := by
  intro u i j hu hi hj v
  obtain ⟨g,hg,eq⟩ := extend hp
  have num : Polytime indexCode unary (fun a => (e.symm (p a.1.1 a.1.2 a.2)).val) :=
    realize _ _ _ g hg (fun a => eq a)
  exact (FPPred.eq (call2 num hu hi hj) (UnaryFn.const (e.symm v).val)).of_iff
    fun _ => by simp [Fin.val_inj]

theorem digit_fp (e : Fin q ≃ K) {x i : BitString → ℕ}
    (hx : UnaryFn x) (hi : UnaryFn i) :
    Fast (fun z => digit e (x z) (i z)) := by
  let hq := positive e
  let decode := fun v => if h : v<q then e ⟨v,h⟩ else 0
  have a := (UnaryFn.const q).powMin hi (hx.add (UnaryFn.const 1))
  have h := (hx.div a).mod (UnaryFn.const q)
  apply (Fast.bounded h q (fun z => Nat.mod_lt _ hq) decode).congr
  intro z
  have eq : x z/min (q^(i z)) (x z+1) = x z/q^(i z) := by
    rcases le_total (q^(i z)) (x z+1) with le|le
    · rw [min_eq_left le]
    · rw [min_eq_right le,Nat.div_eq_of_lt (Nat.lt_succ_self _),Nat.div_eq_of_lt (by omega)]
  simp only [decode,digit,eq,dif_pos hq,dif_pos (Nat.mod_lt _ hq)]

variable [Fintype K] [CharP K 2]

theorem cell_fp (e : Fin q ≃ K) {p : Table K} {m : BitString → ℕ}
    (hp : Access p) (hm : UnaryFn m) {x : BitString → ℕ} (hx : UnaryFn x) :
    Access (fun z => cell e (m z) (p z) (x z)) := by
  intro u i j hu hi hj
  unfold cell
  apply sums (hm.comp hu)
  apply Fast.bin (·*·)
  · exact digit_fp e (hx.comp hu).lift UnaryFn.index
  · have src := mem_FP_comp Cobham.fstBlock_mem_FP hu
    exact Fast.bin (·*·) (hp src UnaryFn.index hi.lift) (hp src UnaryFn.index hj.lift)

omit [Field K] [CharP K 2] in
theorem equal_fp {p M : Table K} {d : BitString → ℕ} (hd : UnaryFn d) (hp : Access p) (ht : Access M) :
    FPPred fun z => ∀ i < d z, ∀ j < d z, p z i j = M z i j := by
  have src := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have eq := Fast.bin (fun x y : K => decide (x=y))
    (hp src UnaryFn.index.lift UnaryFn.index) (ht src UnaryFn.index.lift UnaryFn.index)
  apply (FPPred.forall_lt hd (FPPred.forall_lt hd.lift (eq true))).of_iff
  intro z
  simp [Function.comp_apply]

omit [Fintype K] [CharP K 2] [Field K] in
theorem Access.comp {p : Table K} {u : BitString → BitString} (hp : Access p) (hu : u∈FP) :
    Access (fun z => p (u z)) :=
  fun {_ _ _} hv hi hj => hp (mem_FP_comp hv hu) hi hj

/--
---
conclusion: Lax641446.SpanWriters.machines
---
Extract the digits by capped powers, division and remainder.
The bounded field loops evaluate each matrix entry. Compare
two matrices by two bounded coordinate searches, then count
the representatives and those preceding the target.
-/
theorem machines {K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ} (e : Fin q ≃ K) (d m : BitString → ℕ) (p M : Table K)
    (hd : Polytime id unary d) (hm : Polytime id unary m) (room : Polytime id unary (fun z => q^(m z)))
    (hp : Reads e p) (ht : Reads e M) :
    Polytime id unary (fun z => size e (d z) (m z) (p z)) ∧
    Polytime id unary (fun z => label e (d z) (m z) (p z) (M z)) := by
  have a : Access p := access hp
  have b : Access M := access ht
  have D := unary_of_machine hd
  have L := unary_of_machine hm
  let eq := fun z => same e (d z) (m z) (p z)
  let matchTarget := fun z => hit e (d z) (m z) (p z) (M z)
  have fast := ImageNumbering.fast_rank (same:=eq) (hit:=matchTarget) (unary_of_machine room)
    (fun {u i j} hu hi hj => equal_fp (D.comp hu) (cell_fp e (p:=fun z => p (u z)) (Access.comp (p:=p) a hu) (L.comp hu) hi)
      (cell_fp e (p:=fun z => p (u z)) (Access.comp (p:=p) a hu) (L.comp hu) hj))
    (fun {u i} hu hi => equal_fp (D.comp hu) (cell_fp e (p:=fun z => p (u z)) (Access.comp (p:=p) a hu) (L.comp hu) hi) (Access.comp (p:=M) b hu))
  exact ⟨machine_of_unary fast.1,machine_of_unary fast.2⟩

end
end Lax641446Proofs.SpanWriters
