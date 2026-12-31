import Lax641446.ClauseSubsetSums
import Lax641446Proofs.ClauseInterpolation
import Lax641446Proofs.MinorSlack

namespace Lax641446Proofs.ClauseSubsetSums
open Lax641446.MinorSlack Lax641446.ClauseInterpolation Lax641446.ClauseGates
open Lax641446.GapReduction Lax641446.ClauseSubsetSums
variable {I K : Type} [DecidableEq I] [Field K] [CharP K 2]

/--
---
conclusion: Lax641446.ClauseSubsetSums.twice
---
Split the subsets at a fixed element. Contributions omitting that
element occur twice and cancel. The remaining sum is the double
transform of the restriction to subsets containing the element.
-/
theorem twice (f : Finset I → K) (s : Finset I) : transform (transform f) s=f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [transform]
  | @insert i s hi ih =>
    unfold transform
    rw [Finset.sum_powerset_insert hi]
    have eq (u : Finset I) (hu : u ∈ s.powerset) : i ∉ u :=
      fun h => hi (Finset.mem_powerset.mp hu h)
    rw [Finset.sum_congr rfl (fun u hu => Finset.sum_powerset_insert (eq u hu) f),
      Finset.sum_add_distrib,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    exact ih (fun t => f (insert i t))

variable [Fintype I]

def images (A : Mat I K) (t : Finset I) :=
  ∑ f : I → I with Finset.univ.image f=t, ∏ i, A (f i) i

omit [CharP K 2] in
theorem expand (A : Mat I K) (s : Finset I) :
    (∏ j, ∑ i ∈ s, A i j) = transform (images A) s := by
  rw [Finset.prod_univ_sum (fun _ : I => s) (fun i j => A j i)]
  have stage (f : I → I) : f ∈ Fintype.piFinset (fun _ : I => s) ↔ Finset.univ.image f ⊆ s := by
    simp [Fintype.mem_piFinset,Finset.image_subset_iff]
  have sub (f : I → I) (h : f ∈ Fintype.piFinset (fun _ : I => s)) :
      Finset.univ.image f ∈ s.powerset := Finset.mem_powerset.mpr ((stage f).mp h)
  rw [←Finset.sum_fiberwise_of_maps_to sub]
  apply Finset.sum_congr rfl
  intro t ht
  unfold images
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext f
  simp only [Finset.mem_filter,stage,Finset.mem_univ,true_and]
  exact and_iff_right_of_imp fun eq => eq.symm ▸ Finset.mem_powerset.mp ht

theorem full (A : Mat I K) : images A Finset.univ = Matrix.det A := by
  rw [Matrix.det_apply']
  symm
  unfold images
  apply Finset.sum_bij (fun (p : Equiv.Perm I) _ => (p : I → I))
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.image_univ_of_surjective p.surjective⟩
  · intro p _ q _ eq
    exact Equiv.ext (congrFun eq)
  · intro f hf
    have surj : Function.Surjective f := by
      intro i
      have hi : i ∈ Finset.univ.image f := (Finset.mem_filter.mp hf).2.symm ▸ Finset.mem_univ _
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hi
      exact ⟨j,eq⟩
    have bij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
    exact ⟨Equiv.ofBijective f bij,Finset.mem_univ _,rfl⟩
  · intro p _
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;> simp [h,CharTwo.neg_eq]

/--
---
conclusion: Lax641446.ClauseSubsetSums.determinant
---
Group the expanded product of column sums according to the image
of a function on the coordinate set. The subset transform applied
again retains exactly the surjective functions. They are permutations,
and both possible signs are 1 in characteristic 2.
-/
theorem determinant (A : Mat I K) : sumDet A = Matrix.det A := by
  have eq : Finset.univ.powerset = (Finset.univ : Finset (Finset I)) := by
    ext t
    simp
  rw [←full,←Lax641446.ClauseSubsetSums.twice (images A) Finset.univ]
  unfold sumDet
  simp only [expand]
  conv => rhs; unfold transform; rw [eq]
  rfl

theorem coeff (t : Finset I → K) : coefficients t = transform t := by
  have eq : transform (coefficients t) = t := by
    funext s
    rw [←(ClauseInterpolation.extension t).2 s]
    have subs : s.powerset = Finset.univ.filter (fun u : Finset I => u ⊆ s) := by
      ext u
      simp
    rw [transform,subs,Finset.sum_filter]
    simp [extend,MinorSlack.diag]
  funext s
  exact (Lax641446.ClauseSubsetSums.twice (coefficients t) s).symm.trans (congrArg (fun f => transform f s) eq)

/--
---
conclusion: Lax641446.ClauseSubsetSums.formula
---
On indicator diagonals each principal minor tests containment.
Inverting this subset transform computes the chosen coefficients
exactly. Evaluate the principal minors by the column sum formula.
-/
theorem formula (F : Formula) (address : ℕ → Finset I) (a : Pattern) (A : Mat (Triple I) K) :
    publicTable F address a A =
    ∑ s : Finset (Triple I),
      (∑ t ∈ s.powerset, publicValue F address (slots t) a) *
      sumDet (fun (i j : s) => A i j) := by
  unfold publicTable extend
  rw [coeff]
  apply Finset.sum_congr rfl
  intro s _
  exact congrArg (_ * ·) (Lax641446.ClauseSubsetSums.determinant (I:=↥s) (K:=K) (fun i j => A i j)).symm

end Lax641446Proofs.ClauseSubsetSums
