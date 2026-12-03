import Lax641446.MatrixVerifier
import Mathlib.Tactic

namespace Lax641446Proofs.MatrixVerifier
open Lax641446.MatrixVerifier Lax641446.ClauseOracle Lax641446.ClauseInterpolation Lax641446.TagFields
open Lax641446.OraclePacking Lax641446.RankWalk Lax641446.BlockLayout Lax641446.GapReduction Lax641446.ClauseGates
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d)
variable (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d)

private def view (A : G u) := base (readMaster u k A)

private lemma view_put (A : G u) (b : Bool) (U : AddressBlocks u) :
    view u k (A+put u b U) = view u k A+bank b (flatten u U) := by
  have eq := Lax641446.BlockLayout.bank_read u k b U
  ext i j
  exact congrArg ((view u k A i j) + ·) (congrFun (congrFun eq (.inl i)) (.inl j))

private lemma bare (A : G u) : base (view u k A)=flatten u (addressData u A) := rfl

private lemma swapped (A : G u) (i : Fin 3) :
    matrixBlock (base (view u k (permute u i A))) 0 = matrixBlock (base (view u k A)) i := by
  have eq : swapLabel i (addr 0)=addr i := by simp [swapLabel,addr]
  ext a b
  change (A (swapLabel i (addr 0)) (swapLabel i (addr 0))).val a b = (A (addr i) (addr i)).val a b
  rw [eq]

private lemma second_zero (f : Space (Triple (Fin d)) K → K) (b : Bool) (aff : Affine b f)
    (v w : Lax641446.MinorSlack.Mat (Triple (Fin d)) K) (A : Space (Triple (Fin d)) K) :
    delta (delta f b v) b w A = 0 := by
  obtain ⟨l,e⟩ := aff A
  have banks : bank b (w+v) = bank b w + bank b v := by
    ext i j; rcases i with a|⟨r,i⟩ <;> rcases j with c|⟨s,j⟩ <;> simp [bank,ite_add_zero]
  have sum := e (w+v)
  rw [map_add] at sum
  simp only [delta,banks,←add_assoc] at sum
  have hv := e v; have hw := e w
  unfold delta at *; linear_combination sum-hw-hv

/--
---
conclusion: Lax641446.MatrixVerifier.complete
---
Restrict the packed honest oracle to the actual pencil blocks. The two
factors of each sampled rank-one direction restrict to the master index
set. Selector differences recover the stored fields, and each tag-bank
translation restricts to its stated smaller shift. The affine increment
in each required bank is linear, giving both bank tests at every base.
-/
theorem complete (F : Formula) (address : ℕ → Finset (Fin d)) (assignment : Finset (Fin d) → Bool)
    (sat : ∀ c∈F, c.eval (fun n => assignment (address n))=true) :
    ∃ P : G u → K, Accepts u std k F address P := by
  obtain ⟨D⟩ := Lax641446.ClauseOracle.construct (K:=K) F address assignment sat
  let P := fun A : G u => D.oracle (readMaster u k A)
  have extract (s : Name) (A : G u) : fetch u std k P s A = D.field s (view u k A) := by
    have eq := Lax641446.BlockLayout.selectors u std k s
    have add : readMaster u k (A+select u std k s) = readMaster u k A+selector s := by rw [←eq]; rfl
    exact (congrArg (fun M => D.oracle M-D.oracle (readMaster u k A)) add).trans (D.access s _)
  have single (s : Name) (r : Bool) (U : AddressBlocks u) (A : G u) :
      step u (fetch u std k P s) r U A = delta (D.field s) r (flatten u U) (view u k A) := by
    simp only [step,delta,extract,view_put]
  have mixed (s : Name) (r b : Bool) (U V : AddressBlocks u) (A : G u) :
      step u (step u (fetch u std k P s) r U) b V A = delta (delta (D.field s) r (flatten u U)) b (flatten u V) (view u k A) := by
    change step u (fetch u std k P s) r U (A+put u b V) - step u (fetch u std k P s) r U A = _
    rw [single,single,view_put]; rfl
  have aff (e : Equation) (s : Fin 3) (r : Bool) (hr : Required s r) : Affine r (D.field (.slack e s)) := by
    obtain ⟨a,b,c,f⟩ := D.bank_affine e
    rcases hr with rfl|rfl
    · fin_cases s <;> assumption
    · cases r <;> assumption
  refine ⟨P,?_⟩
  constructor
  · intro A j c e
    let l (i : Addresses (Fin d) ⊕ Name) := c (coord k i).1 * u j (coord k i).2
    let r (i : Addresses (Fin d) ⊕ Name) := e (coord k i).1 * u j (coord k i).2
    obtain ⟨p,hp,ev⟩ := D.quadratic (readMaster u k A) l r
    refine ⟨p,hp,fun t => (ev t).trans (congrArg D.oracle ?_)⟩
    ext i y; simp [readMaster,direction,atom,outer,l,r]; ring
  · intro e A
    have xi (i : Fin 3) : fetch u std k P .assignment (permute u i A) = D.X (matrixBlock (base (view u k A)) i) := by
      rw [extract,D.assignment_field,swapped]
    have y (a : Pattern) : fetch u std k P (.gate false a) A=D.Y a (base (view u k A)) := (extract _ _).trans (D.gate_fields a _).1
    have z (a : Pattern) : fetch u std k P (.gate true a) A=D.Z a (base (view u k A)) := (extract _ _).trans (D.gate_fields a _).2
    have left : mainValue u std k F address P e A=discrepancy F address D.X D.Y D.Z e (base (view u k A)) := by
      cases e <;> simp [mainValue,discrepancy,xi,y,z,bare]
    rw [left,D.shifts e (view u k A)]
    obtain ⟨v,w,z⟩ := Lax641446.BlockLayout.shifts u std (addressData u A)
    simp only [slackValue,single,mixed,v,w,z,bare]
  · intro A V hv
    rw [extract,extract,D.assignment_field,D.assignment_field]
    apply congrArg D.X; ext i j
    change ((A (addr 0) (addr 0))+(V (addr 0) (addr 0))).val i j = _
    rw [hv,add_zero]; rfl
  · intro e s r hr v w A
    rw [mixed]; exact second_zero _ _ (aff e s r hr) _ _ _
  · intro e s r hr a v A
    obtain ⟨l,hl⟩ := aff e s r hr (view u k A)
    rw [single,single,hl,hl]
    change l (a • flatten u v)=a*l (flatten u v)
    exact l.map_smul a _

end
end Lax641446Proofs.MatrixVerifier
