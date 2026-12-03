import Lax641446.MaskedParity
import Lax641446Proofs.FourCalibration
import Mathlib.Tactic

namespace Lax641446Proofs.MaskedParity

open Lax641446.MaskedParity Lax641446.MaskedParity.Presentation Lax641446.TagDichotomy
open Lax641446.FourCalibration Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrefixLaws
open Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open scoped BigOperators Classical
noncomputable section

theorem average {b : ℕ} (P : Presentation b) (g : (Fin 4 → Fin b) → ℝ) :
    mean P.four.law (fun e => g (P.four.query e)) =
    𝔼 t : Times P.K, mean P.directions (fun h => 𝔼 x, g (fun i => P.position t h i x)) := by
  let f (s : P.Seed) := g (fun i => P.position s.1.1 s.1.2 i s.2)
  have outer := mean_map P.raw (Fintype.equivFin P.Seed) (fun e => f ((Fintype.equivFin P.Seed).symm e))
  simp only [Equiv.symm_apply_apply] at outer
  rw [show mean P.four.law (fun e => g (P.four.query e)) = mean P.raw f from outer]
  rw [raw,mean_joint,mean_joint,mean_uniform]
  simp only [f,mean_uniform]

/--
---
conclusion: Lax641446.MaskedParity.Presentation.marginals
---
Condition on the times and the direction. Translation of the origin and multiplication
of its nonzero mask by the Lagrange weight give a bijection of the uniform position space.
-/
theorem marginals {b : ℕ} (P : Presentation b) (i : Fin 4) (f : Fin b → ℝ) :
    mean P.four.law (fun e => f (P.four.query e i)) = 𝔼 a, f a := by
  rw [average P (fun a => f (a i))]
  have inner (t h) : (𝔼 x, f (P.position t h i x))=𝔼 a, f a :=
    Fintype.expect_equiv (P.position t h i) _ _ (fun _ => rfl)
  let := P.fourTimes
  simp only [inner,mean_const,Fintype.expect_const]

theorem reindex_weight {K : Type} [Field K] (t : Times K) (p : Equiv.Perm (Fin 4)) (i : Fin 4) :
    weight ((p.toEmbedding).trans t) i = weight t (p i) := by
  have denom : denominator ((p.toEmbedding).trans t) i = denominator t (p i) := by
    apply Finset.prod_equiv p
    · intro j; simp
    · intro j _; rfl
  apply inv_injective
  apply Units.ext
  exact denom

/--
---
conclusion: Lax641446.MaskedParity.Presentation.exchangeable
---
Permuting the four times permutes the four interpolation weights in the same way.
Precomposition with this permutation preserves the uniform law on injective time lists.
-/
theorem exchangeable {b : ℕ} (P : Presentation b) : Lax641446.ProductMixing.Exchangeable P.four := by
  intro p g
  rw [average P (fun a => g (fun i => a (p i))),average P g]
  let perm := p.symm.embeddingCongr (Equiv.refl P.K)
  have reindex (t : Times P.K) (h : P.space) (x) (i) :
      P.position (perm t) h i x=P.position t h (p i) x := by
    change P.label (x.1+t (p i) • h,x.2*weight (p.toEmbedding.trans t) i) = _
    rw [reindex_weight]; rfl
  apply Fintype.expect_equiv perm
  intro t
  simp only [reindex]

theorem degree_check {K : Type} [Field K] (t : Times K) (p : Polynomial K) (small : p.natDegree ≤ 2) :
    ∑ i, (weight t i:K)*p.eval (t i)=0 := by
  have hd : p.degree < ↑(Finset.univ : Finset (Fin 4)).card := by
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    norm_cast; simpa using (show p.natDegree < 4 by omega)
  have coeff := Lagrange.coeff_eq_sum (s:=Finset.univ) (v:=fun i => t i) t.injective.injOn hd
  have zero : p.coeff 3=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [Finset.card_univ,Fintype.card_fin,show 4-1=3 by rfl,zero] at coeff
  simpa only [weight,Units.val_inv_eq_inv_val,Units.val_mk0,denominator,div_eq_inv_mul] using coeff.symm

/--
---
conclusion: Lax641446.MaskedParity.Presentation.parity
---
The cubic coefficient of the four-node interpolant of a quadratic is zero.
Multiplying that identity by the common mask and applying the additive bit map
gives the even parity identity at every positive-probability seed.
-/
theorem parity {b : ℕ} (P : Presentation b) (ℓ : P.K →+ ZMod 2) (f : P.space → P.K)
    (lines : ∀ x h, 0 < P.directions.weight h → ∃ p : Polynomial P.K,
      p.natDegree ≤ 2 ∧ ∀ a : P.K, p.eval a = f (x+a • h))
    (e : Fin P.four.seeds) (pos : 0 < P.four.law.weight e) :
    odd (fun i => P.encode ℓ f (P.four.query e i))=false := by
  let s := (Fintype.equivFin P.Seed).symm e
  have weightEq : P.four.law.weight e=P.raw.weight s := map_equiv_weight P.raw (Fintype.equivFin P.Seed) e
  have direction : 0 < P.directions.weight s.1.2 := by
    by_contra! le
    have zero := le_antisymm le (P.directions.nonnegative s.1.2)
    rw [weightEq] at pos
    change 0 < (((uniform _ P.fourTimes).weight s.1.1*P.directions.weight s.1.2)*_) at pos
    simp [zero] at pos
  obtain ⟨p,small,values⟩ := lines s.2.1 s.1.2 direction
  let val (i : Fin 4) := ℓ (((s.2.2:P.K)*(weight s.1.1 i:P.K))*f (s.2.1+s.1.1 i • s.1.2))
  have sum : ∑ i, val i=0 := by
    simp only [val,← map_sum,mul_assoc,← values,← Finset.mul_sum,degree_check _ p small,mul_zero,map_zero]
  have yes : ∀ a b c d : ZMod 2, a+(b+(c+d))=0 →
      ((decide (a≠0)) ^^ ((decide (b≠0)) ^^ ((decide (c≠0)) ^^ (decide (d≠0)))))=false := by decide
  have point (i : Fin 4) : P.encode ℓ f (P.four.query e i)=decide (val i ≠ 0) := by
    simp [encode,four,position,val,s]
  simp only [odd,point]
  apply yes
  simpa only [Fin.sum_univ_four,add_assoc] using sum

end
end Lax641446Proofs.MaskedParity
