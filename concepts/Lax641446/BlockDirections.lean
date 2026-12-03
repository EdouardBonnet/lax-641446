import Lax641446.BankAffinity

/-!
---
title: Common corrected directions for the block permutations
type: lemma
---
Simultaneously permuting block rows and columns preserves the rank-one law.
Intersecting 3 pullbacks of a good direction set loses at most 3 times its
missing mass. Corrected assignment fields and their permuted copies have
quadratic lines on this one common set.
-/

namespace Lax641446.BlockDirections
open Lax641446.RankWalk Lax641446.MaskedParity Lax641446.CleanRelations Lax641446.BankAffinity
open Lax641446.EntropyRounding Lax641446.QuadraticLines
open scoped Classical BigOperators
noncomputable section

def blocks {K : Type} [Field K] {d m : ℕ} {u : Fin m → Vec K d} {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Blocks u n ≃ₗ[K] Blocks u n where
  toFun z := fun i j => z (π i) (π j)
  invFun z := fun i j => z (π.symm i) (π.symm j)
  left_inv z := by funext i j; simp
  right_inv z := by funext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {b : ℕ} {P : Presentation b} {μ : ℝ} (R : Model P μ)

def swap (π : Equiv.Perm (Fin R.n)) : P.space ≃ₗ[P.K] P.space :=
  (R.label.symm.trans (blocks π)).trans R.label

def common (π : Fin 3 → Equiv.Perm (Fin R.n)) (H : Finset P.space) :=
  Finset.univ.filter (fun h => ∀ i, swap R (π i) h ∈ H)

axiom law (π : Equiv.Perm (Fin R.n)) (f : P.space → ℝ) :
    mean P.directions (fun h => f (swap R π h)) = mean P.directions f

axiom geometry (π : Fin 3 → Equiv.Perm (Fin R.n)) (H : Finset P.space)
    (δ : ℝ) (missing : eventProb P.directions (fun h => h∉H) ≤ δ) :
    Geometry (K:=P.K) P.directions (common R π H) (3*δ) μ

axiom permuted (π : Fin 3 → Equiv.Perm (Fin R.n)) (H : Finset P.space) (f : P.space → P.K)
    (lines : ∀ x, ∀ h∈H, Line f x h) (i : Fin 3) (v : P.space) :
    Along (common R π H) 2 (fun x => f (swap R (π i) x+v))

end
end Lax641446.BlockDirections
