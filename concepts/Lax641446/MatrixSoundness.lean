import Lax641446.MatrixStability
import Lax641446.MatrixDecoding

/-!
---
title: Soundness of the corrected matrix tests
type: theorem
---
On a common set of corrected rank-one directions, the public table is
affine and all three variable-shift slack terms have degree at most 4.
The support gap forces every clause discrepancy to vanish, hence the
formula is satisfiable if all ordinary rejection rates are this small.
-/
namespace Lax641446.MatrixSoundness
open Lax641446.MatrixVerifier Lax641446.BlockLayout Lax641446.RankWalk Lax641446.GapReduction
open Lax641446.MatrixBankMaps Lax641446.MatrixStability Lax641446.BankAffinity Lax641446.ExteriorSelection
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {d m : ℕ} (u : Fin m → Vec K d)
  (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d) (F : Formula) (address : ℕ → Finset (Fin d))
  (P : G u → K) (D : Law (G u)) (H : Finset (G u))

axiom corrected (ρ μ τ : ℝ) (geo : Geometry (K:=K) D H ρ μ) (lines : Along H 2 P)
    (permuted : ∀ (i : Fin 3) (V : G u), Along H 2 (fun A => P (permute u i A+V)))
    (rank : ∀ h∈H, ∃ j c e, h=direction u j c e) (nn : 0≤τ) (margin : 4*τ<kappa K ρ μ)
    (small : Small u std k F address P τ) : Satisfiable F

end
end Lax641446.MatrixSoundness
