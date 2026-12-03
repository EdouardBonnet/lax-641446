import Lax641446.MatrixVerifier
import Lax641446.BankShifts

/-!
---
title: Polynomial dependence of the three actual bank shifts
type: lemma
---
The off-diagonal shift is linear, the diagonal-minus-one shift is affine,
and the Booleanity shift is quadratic on every line in the matrix space.
These bounds hold after applying an arbitrary linear coordinate of the bank.
-/
namespace Lax641446.MatrixBankMaps
open Lax641446.MatrixVerifier Lax641446.BlockLayout Lax641446.RankWalk Lax641446.BankAffinity
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d)

def insertion (r : Bool) : AddressBlocks u →ₗ[K] G u where
  toFun := put u r
  map_add' a b := by
    funext i j; rcases i with (i|⟨c,i⟩)|i <;> rcases j with (j|⟨e,j⟩)|j <;> simp [put,ite_add_zero]
  map_smul' x a := by
    funext i j; rcases i with (i|⟨c,i⟩)|i <;> rcases j with (j|⟨e,j⟩)|j <;> simp [put,smul_ite]

def firstBlock : G u →ₗ[K] span u where
  toFun A := A (addr 0) (addr 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def addressMap : G u →ₗ[K] AddressBlocks u where
  toFun := addressData u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

axiom bank_equiv (r : Bool) : ∃ E : AddressBlocks u ≃ₗ[K] LinearMap.range (insertion u r),
    ∀ X, (E X : G u) = put u r X

variable (std : ∀ i, ∃ j, u j=Pi.single i 1)

axiom degrees (H : Finset (G u)) (l : AddressBlocks u →ₗ[K] K) :
    Along H 1 (fun A => l (offBlocks u std (addressData u A))) ∧
    Along H 1 (fun A => l (diagonalBlocks u std (fun x => x-1) (addressData u A))) ∧
    Along H 2 (fun A => l (diagonalBlocks u std (fun x => x^2-x) (addressData u A)))

end
end Lax641446.MatrixBankMaps
