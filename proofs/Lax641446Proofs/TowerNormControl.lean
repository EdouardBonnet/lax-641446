import Lax641446.TowerNormControl
import Mathlib.Tactic

namespace Lax641446Proofs.TowerNormControl
open Polynomial Lax641446.TowerIntegral Lax641446.TowerNormPolynomial Lax641446.EvaluationPencil Lax641446.TowerNormControl
open scoped BigOperators Classical
noncomputable section
variable {K k : Type} [Field K] [Field k] [Algebra K k]

/--
---
conclusion: Lax641446.TowerNormControl.control
---
Finite regularity removes the reduced denominator, and the order at
infinity bounds the numerator degree. At a given base value, its root
multiplicity counts all vanishing branches. The multiset of these
values thus fits in its root multiset, and the corresponding product of
linear factors is a certificate over the ground field.
-/
theorem control [IsAlgClosed k] {m : ℕ} (L : Submodule K (Fin m → K)) (base : Fin m → K)
    (D : ℕ) (rate : ℝ) (budget : (D:ℝ)≤rate*m)
    (localNorms : ∀ g∈squareSpace L, g≠0 → ∃ f : RatFunc k, f≠0 ∧
      (∀ b, finitePoint b f∈Set.range (incl k)) ∧
      ((incl k PowerSeries.X)^D*infinityValue f∈Set.range (incl k)) ∧
      ∀ b∈Set.range base, ∃ u : Fin m → PowerSeries k,
        finitePoint (algebraMap K k b) f=incl k (∏ i,u i) ∧
        ∀ i, base i=b → g i=0 → (u i).constantCoeff=0) :
    NormControl L rate := by
  refine ⟨base,fun g hg gnz => ?_⟩
  obtain ⟨f,nz,finite,infty,atBase⟩ := localNorms g hg gnz
  let p := f.num
  have eq := Lax641446.TowerNormPolynomial.polynomial f finite
  have pnz : p≠0 := by intro z; change f.num=0 at z; exact nz (eq.trans ((congrArg (algebraMap (Polynomial k) (RatFunc k)) z).trans (map_zero _)))
  have den : f.denom=1 := (congrArg RatFunc.denom eq).trans (RatFunc.denom_algebraMap _)
  have deg : p.natDegree≤D := Lax641446.TowerNormPolynomial.degree p D (by simpa only [infinityValue,den,eval₂_one,div_one] using infty)
  let Z := Finset.univ.filter (fun i => g i=0)
  let vals := Z.val.map base
  let ι := algebraMap K k
  have included : vals.map ι ≤ p.roots := by
    apply Multiset.le_iff_count.mpr
    intro a
    by_cases ha : a∈(vals.map ι)
    · obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨j,_,jb⟩ := Multiset.mem_map.mp hb
      obtain ⟨u,prod,zeros⟩ := atBase b ⟨j,jb⟩
      have fp : finitePoint (ι b) f=incl k (translate (ι b) p) := by
        calc finitePoint (ι b) f=finitePoint (ι b) (algebraMap (Polynomial k) (RatFunc k) p) := congrArg _ eq
             _ = _ := IsFractionRing.lift_algebraMap _ p
      have un : translate (ι b) p=∏ i,u i := IsFractionRing.injective (PowerSeries k) (LaurentSeries k) (fp.symm.trans prod)
      rw [Polynomial.count_roots]
      apply le_trans _ (Lax641446.TowerNormPolynomial.multiplicity p pnz (ι b) m u un)
      rw [Multiset.count_map_eq_count' ι vals ι.injective, Multiset.count_eq_card_filter_eq]
      change Multiset.card ((Z.val.map base).filter (fun a => b=a)) ≤ _
      rw [Multiset.filter_map,Multiset.card_map]
      change (Z.filter (fun j => b=base j)).card≤_
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,zeros i he.symm (Finset.mem_filter.mp hi).2⟩
    · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
  let witness : Polynomial K := (vals.map (fun b => X-C b)).prod
  refine ⟨witness,(monic_multisetProd_X_sub_C vals).ne_zero,?_,fun b => ?_⟩
  · have count : vals.card≤D := (by simpa using Multiset.card_le_card included : vals.card≤p.roots.card) |>.trans (p.card_roots'.trans deg)
    rw [show witness.natDegree=vals.card from natDegree_multiset_prod_X_sub_C_eq_card _]
    exact (by exact_mod_cast count : (vals.card:ℝ)≤D).trans budget
  · rw [←Polynomial.count_roots,show witness.roots=vals from roots_multiset_prod_X_sub_C _]

end
end Lax641446Proofs.TowerNormControl
