import Lax641446.MatrixStability
import Lax641446Proofs.BankAffinity
import Lax641446Proofs.MaskedWalk
import Mathlib.Tactic

namespace Lax641446Proofs.MatrixStability
open Lax641446.MatrixStability Lax641446.MatrixQuestions Lax641446.MatrixBankMaps Lax641446.MatrixVerifier Lax641446.ClauseOracle
open Lax641446.ClauseInterpolation Lax641446.BlockLayout Lax641446.RankWalk Lax641446.GapReduction
open Lax641446.BankAffinity Lax641446.BankShifts Lax641446.ExteriorSelection Lax641446.FiniteWeights Lax641446.LineSupport
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {d m : ℕ} (u : Fin m → Vec K d)
variable (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d)
variable (F : Formula) (address : ℕ → Finset (Fin d)) (P : G u → K)

theorem density_eq (f : G u → K) : density (support f)=𝔼 A : G u, indicator (decide (f A≠0)) := by
  rw [Fintype.expect_eq_sum_div_card]
  apply congrArg (fun x : ℝ => x / Fintype.card (G u))
  change ((Finset.univ.filter (fun A => f A≠0)).card:ℝ)=_
  rw [←Finset.sum_boole (R:=ℝ) (fun A : G u => f A≠0) Finset.univ]
  apply Finset.sum_congr rfl
  intro A _; by_cases h : f A=0 <;> simp [indicator,h]

/--
---
conclusion: Lax641446.MatrixStability.exactTests
---
The invariance parameter runs uniformly through the kernel of first-block
projection. The two bank parameters run independently through the bank
range under its insertion equivalence. The rejection probabilities are
the averaged support densities for the translation or scalar discrepancies.
The exactification theorems therefore apply on these subspaces.
-/
theorem exactTests (D : Law (G u)) (H : Finset (G u)) (ρ μ τ : ℝ)
    (geo : Geometry (K:=K) D H ρ μ) (lines : Along H 2 P) (nn : 0≤τ)
    (margin : 4*τ<kappa K ρ μ) (small : Small u std k F address P τ) :
    (∀ (A V : G u), V (addr 0) (addr 0)=0 → fetch u std k P .assignment (A+V)=fetch u std k P .assignment A) ∧
    ∀ (e : Equation) (s : Fin 3) (r : Bool), Required s r →
      AffineOn (LinearMap.range (insertion u r)) (fetch u std k P (.slack e s)) := by
  have line (s : Name) : Along H 2 (fetch u std k P s) := Lax641446Proofs.BankAffinity.along_diff lines _
  constructor
  · let B := LinearMap.ker (firstBlock u)
    let E : Parameters u (.invariance : Kind K) ≃ B :=
      ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x.val,x.property⟩,fun _ => rfl,fun _ => rfl⟩
    let L := fetch u std k P .assignment
    let w (v : B) := density (support (diff L (v:G u)))
    have price : (𝔼 v : B, w v) ≤ τ := by
      refine Eq.trans_le ?_ (small .invariance)
      apply (Fintype.expect_equiv E _ w ?_).symm
      intro z
      exact (density_eq u (diff L (E z:G u))).symm
    have exactLaw := Lax641446.BankAffinity.invariant D H ρ μ geo B L (line _) τ (by linarith) price
    exact fun A V hv => exactLaw ⟨V,hv⟩ A
  · intro e s r hr
    let B := LinearMap.range (insertion u r)
    let _ : Fintype B := Subtype.fintype (fun v : G u => v∈B)
    let f := fetch u std k P (.slack e s)
    let ix : BankTest := ⟨(s,r),hr⟩
    obtain ⟨E,co⟩ := Lax641446.MatrixBankMaps.bank_equiv u r
    apply Lax641446.BankAffinity.affine D H ρ μ geo B f (line _) τ margin
    · let c (v : B × B) := density (support (diff (diff f (v.1:G u)) (v.2:G u)))
      let pair : Parameters u (.additive e ix) ≃ B × B := (E.toEquiv.prodCongr E.toEquiv).trans (Equiv.prodComm _ _)
      refine Eq.trans_le ?_ (small (.additive e ix))
      refine (Lax641446Proofs.MaskedWalk.expect_product (fun z : B × B => c z.swap)).symm.trans ?_
      apply (Fintype.expect_equiv pair _ (fun z : B × B => c z.swap) ?_).symm
      rintro ⟨v,w⟩
      change _ = density (support (diff (diff f (E v:G u)) (E w:G u)))
      rw [density_eq,co,co]; rfl
    · intro a
      let c (v : B) := density (support (scalarError f a (v:G u)))
      let one : Parameters u (.homogeneous e ix a) ≃ B := E.toEquiv
      refine Eq.trans_le ?_ (small (.homogeneous e ix a))
      apply (Fintype.expect_equiv one _ c ?_).symm
      intro v
      change AddressBlocks u at v
      change _ = density (support (scalarError f a (E v:G u)))
      rw [density_eq,co]
      have mul : put u r (a • (v:AddressBlocks u))=a • put u r v := (insertion u r).map_smul _ _
      apply Finset.expect_congr rfl; intro A _
      change indicator (decide (step u f r (a • (v:AddressBlocks u)) A - a*step u f r v A ≠0))=_
      unfold step; rw [mul]; rfl

end
end Lax641446Proofs.MatrixStability
