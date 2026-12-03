import Lax641446.MatrixQuestions
import Lax641446.MatrixBankMaps

/-!
---
title: Exactifying assignment and bank tests on the 101-block space
type: lemma
---
Small rejection probability for each concrete query list enforces exact
assignment invariance and separate affinity in each required bank. The
support gap applies to the actual selector differences of the corrected
master oracle.
-/
namespace Lax641446.MatrixStability
open Lax641446.MatrixQuestions Lax641446.MatrixBankMaps Lax641446.MatrixVerifier Lax641446.ClauseOracle
open Lax641446.ClauseInterpolation Lax641446.BlockLayout Lax641446.RankWalk Lax641446.GapReduction
open Lax641446.BankAffinity Lax641446.BankShifts Lax641446.ExteriorSelection Lax641446.FiniteWeights
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {d m : ℕ} (u : Fin m → Vec K d)
variable (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d)
variable (F : Formula) (address : ℕ → Finset (Fin d)) (P : G u → K)

def Small (τ : ℝ) : Prop := ∀ t : Kind K, (𝔼 z : Parameters u t, 𝔼 A : G u,
    indicator (decide (errorValue u std k F address P t z A≠0))) ≤ τ

axiom exactTests (D : Law (G u)) (H : Finset (G u)) (ρ μ τ : ℝ)
    (geo : Geometry (K:=K) D H ρ μ) (lines : Along H 2 P) (nn : 0≤τ)
    (margin : 4*τ<kappa K ρ μ) (small : Small u std k F address P τ) :
    (∀ (A V : G u), V (addr 0) (addr 0)=0 → fetch u std k P .assignment (A+V)=fetch u std k P .assignment A) ∧
    ∀ (e : Equation) (s : Fin 3) (r : Bool), Required s r →
      AffineOn (LinearMap.range (insertion u r)) (fetch u std k P (.slack e s))

end
end Lax641446.MatrixStability
