import Lax641446.QueryLists
import Lax641446Proofs.CleanRelations
import Mathlib.Tactic

namespace Lax641446Proofs.QueryLists
open Lax641446.QueryLists Lax641446.MaskedParity Lax641446.FieldQuestions Lax641446.ExteriorSelection
open Lax641446.EntropyRounding Lax641446.PrefixLaws Lax641446.CleanRelations Lax641446.FiniteWeights
open Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration Lax641446Proofs.CleanRelations
open scoped Classical BigOperators
noncomputable section
variable {V K : Type}

/--
---
conclusion: Lax641446.QueryLists.join_run
---
The two injections into the concatenated list recover each original
position, including equal positions among or between the two lists.
-/
theorem join_run (E F : Expr V K) (op : K → K → K) (P : V → K) (x : V) :
    (E.join F op).run P x = op (E.run P x) (F.run P x) := by simp [Expr.run,Expr.join]

variable {b : ℕ} (P : Presentation b) {S : Type} [Fintype S] [Fintype V] [Nonempty V]
  (label : V ≃ P.space) (law : Law S) (E : S → Expr V P.K) (n : ℕ) (bound : ∀ s, (E s).arity≤n)

omit [Fintype S] [Fintype V] [Nonempty V] in
private lemma slot (s : S) (i : Fin (E s).arity) : (E s).padded (Fin.castLE (bound s) i)=(E s).location i := by
  simp [Expr.padded,i.isLt]

omit [Fintype S] [Fintype V] [Nonempty V] in
private lemma answer (s : S) (v : Fin n → P.K) (i : Fin (E s).arity) :
    takeAnswer P n v i=v (Fin.castLE (bound s) i) := by
  simp only [takeAnswer,dif_pos (lt_of_lt_of_le i.isLt (bound s))]; rfl

/--
---
conclusion: Lax641446.QueryLists.uniform
---
For each parameter seed, every individual location permutes the uniform
base, including padding locations. Relabel the uniform average and
then average the constant result over the seeds.
-/
theorem uniform : Uniform P (compile P label law E n) := by
  intro i g
  let ix := Fintype.equivFin (S × V)
  change mean (mapLaw (Lax641446.FourCalibration.joint law (Lax641446.FourCalibration.uniform V inferInstance)) ix)
    (fun q => g (label ((E (ix.symm q).1).padded i (ix.symm q).2))) = _
  rw [mean_map]; simp only [Equiv.symm_apply_apply,mean_joint,mean_uniform]
  apply (mean_congr _ (fun s _ => ?_)).trans (mean_const _ _)
  exact Fintype.expect_equiv (((E s).padded i).trans label) _ _ (fun _ => rfl)

/--
---
conclusion: Lax641446.QueryLists.rejection_eq
---
Evaluate the compiled predicate at the actual oracle answers. Removing
padding gives the expression on exactly the original list. Expanding
the seed law yields the probability of a nonzero discrepancy.
-/
theorem rejection_eq (bound : ∀ s, (E s).arity≤n) (f : P.space → P.K) :
    rejection P (compile P label law E n) f =
    mean law (fun s => 𝔼 x : V, indicator (decide ((E s).run (f ∘ label) x ≠ 0))) := by
  let ix := Fintype.equivFin (S × V)
  let T := compile P label law E n
  let bad (q : Fin (Fintype.card (S × V))) := ¬T.check q (fun j => f (T.query q j))
  unfold rejection eventProb
  rw [compile,mean_map]; simp only [mean_joint,mean_uniform]
  apply mean_congr; intro s _
  apply Finset.expect_congr rfl; intro x _
  have chk : bad (ix (s,x)) ↔ (E s).run (f ∘ label) x ≠ 0 := by
    let checkAt (p : S × V) := (E p.1).result p.2
      (takeAnswer P n (fun j => f (label ((E p.1).padded j p.2))))=0
    change (¬checkAt (ix.symm (ix (s,x)))) ↔ _
    rw [Equiv.symm_apply_apply]
    change (¬((E s).result x (fun i => takeAnswer P n (fun j => f (label ((E s).padded j x))) i)) = 0) ↔ _
    simp only [answer P E n bound,slot,Expr.run,Function.comp_apply]
  split
  · rename_i hbad; have h := chk.mp hbad; simp [indicator,h]
  · rename_i hgood; have h := not_congr chk |>.mp hgood; simp [indicator,h]

/--
---
conclusion: Lax641446.QueryLists.accepts
---
At any seed with zero discrepancy, reading its oracle at the compiled
query locations witnesses exact acceptance.
-/
theorem accepts (bound : ∀ s, (E s).arity≤n) (f : P.space → P.K) (ok : ∀ s x, (E s).run (f ∘ label) x=0) :
    ∀ e, (compile P label law E n).check e
      (fun i => f ((compile P label law E n).query e i)) := by
  intro e
  let s := (Fintype.equivFin (S × V)).symm e
  change (E s.1).result s.2 (fun i => takeAnswer P n (fun j => f (label ((E s.1).padded j s.2))) i)=0
  simp only [answer P E n bound,slot]; exact ok s.1 s.2

end
end Lax641446Proofs.QueryLists
