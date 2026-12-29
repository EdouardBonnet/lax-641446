import Lax641446.TowerPowerColumns
import Lax641446.TowerSectionMap

/-!
---
title: Numbering the ground coefficients and expanding their Frobenius image
type: construction
---
A column number consists of a base-r monomial index followed by
the degree of a numerator coefficient. This explicit numbering
permutes the earlier coordinate space. A power of the field
cardinality acts on the column functions and fixes the input scalars.
-/
namespace Lax641446.TowerPackedColumns
open Lax641446.TowerField Lax641446.TowerGroundSpace Lax641446.TowerGlobalSpace
open Lax641446.TowerCompanion Lax641446.TowerPowerColumns
variable {F K : Type} [Field F] [Field K] [Algebra F K] {r n w : ℕ}

def decode (r n w : ℕ) (a : Fin (r^n*w)) : Index r n × Fin w :=
  let p := finProdFinEquiv.symm a
  (finFunctionFinEquiv.symm p.1,p.2)

noncomputable def sectionAt (L : Level K r n) (H : ℕ) (x : Fin (r^n*w) → F) : L.F :=
  ∑ a, let z := decode r n w a
       (RatFunc.C (algebraMap F K (x a)) * scale K r H z.2.val) • L.basis z.1

open scoped Classical in
axiom packing_eq [CharP K 2] [IsAlgClosed K] (s : ℕ) (pos : 0<s) (n H : ℕ)
    (L : Level K (2^s) n) (F : Type) [Field F] [Algebra F K] :
    let r := 2^s
    let A := fixed K r
    let w := (r+1)*H+1
    ∃ σ : Fin (length (r^n) A H) ≃ Fin (r^n*w),
      ∀ x : Fin (r^n*w) → F, sectionAt L H x = groundValue F L A H (x ∘ σ)

axiom image [Fintype F] (L : Level K r n) (H l : ℕ) (x : Fin (r^n*w) → F) (j : Index r n) :
    let Q := (Fintype.card F)^l
    L.basis.repr ((sectionAt L H x)^Q) j =
      ∑ a, let z := decode r n w a
           RatFunc.C (algebraMap F K (x a)) *
             (scale K r H z.2.val ^ Q * L.basis.repr ((L.basis z.1)^Q) j)

end Lax641446.TowerPackedColumns
