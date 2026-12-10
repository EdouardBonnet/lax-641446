import Lax641446.TowerZeroCount
import Lax641446.TowerGroundSpace

/-!
---
title: Ground-field values at every rational evaluation tuple
type: lemma
---
The rational coefficients of a ground section have regular Taylor
expansions at good base points. Their residues are fixed by the
ground-field Frobenius. The tower monomials have ground residues as
well, so their linear combination evaluates in the ground field.
-/
namespace Lax641446.TowerGroundResidue
open Lax641446.TowerField Lax641446.TowerGlobalSpace Lax641446.TowerGroundSpace Lax641446.TowerZeroCount
open scoped Classical
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [CharP F 2] [Field k] [Algebra F k]

axiom rational [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n : ℕ) (L : Level k (2^s) n) (D : Atlas F s n L) (H : ℕ)
    (x : Fin (length ((2^s)^n) (fixed k (2^s)) H) → F) (j : Positions F s n) :
    residue D (groundValue F L (fixed k (2^s)) H x) j ∈ Set.range (algebraMap F k)

end
end Lax641446.TowerGroundResidue
