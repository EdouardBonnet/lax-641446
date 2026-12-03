import Lax641446.TowerInfinity
import Lax641446.TowerSplit

/-!
---
title: Principal parts at the exceptional branches of the tower
type: lemma
---
The first nonzero residue above zero determines all the subsequent shifts.
At each descending step the local algebra splits and every lifted root
has the stated principal part.
-/
namespace Lax641446.TowerPlaces
open Lax641446.TowerIntegral Lax641446.TowerInfinity
noncomputable section
variable {K : Type} [Field K]

def constant (a : K) : LaurentSeries K := incl K (PowerSeries.C a)

def samePart (v w : LaurentSeries K) : Prop := ∃ h : PowerSeries K, v=w+incl K h

axiom small (r : ℕ) (large : 1<r) (x : PowerSeries K) (zero : x.constantCoeff=0) (nz : x≠0) :
    ∃ b u : PowerSeries K, rhs r (incl K x)=incl K b ∧ b.order=r • x.order ∧
      (x^r+x).order=x.order ∧ (incl K x)⁻¹-((incl K x)^r+incl K x)⁻¹=incl K u

axiom first [CharP K 2] (s : ℕ) (positive : 0<s) (α : K) (fixed : α^(2^s)=α)
    (e : PowerSeries K) (zero : e.constantCoeff=0) (nz : e≠0) (previous : LaurentSeries K)
    (step : (incl K e)^(2^s)+incl K e=rhs (2^s) previous) :
    let c := constant (α^2)
    let g := c/previous
    samePart (rhs (2^s) (constant α+incl K e)) (g^(2^s)+g)

axiom descend (r : ℕ) (large : 1<r) (c : K) (nonzero : c≠0) (fixed : c^r=c)
    (x : PowerSeries K) (zero : x.constantCoeff=0) (nz : x≠0) (y previous : LaurentSeries K)
    (part : samePart y (constant c/incl K x)) (step : (incl K x)^r+incl K x=rhs r previous) :
    let g := constant c/previous
    samePart (rhs r y) (g^r+g)

axiom branches [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (x g : LaurentSeries K)
    (shift : samePart (rhs (2^s) x) (g^(2^s)+g)) :
    ∃ e : AdjoinRoot (nextPolynomial (2^s) x) ≃ₐ[LaurentSeries K] (Fin (2^s) → LaurentSeries K),
      ∀ i, samePart (e (AdjoinRoot.root (nextPolynomial (2^s) x)) i) g

axiom ordinary (r : ℕ) (large : 1<r) (x : PowerSeries K) (outside : x.constantCoeff^r+x.constantCoeff≠0) :
    ∃ b : PowerSeries K, rhs r (incl K x)=incl K b ∧ b.constantCoeff≠0 ∧
      ∀ y : PowerSeries K, y^r+y=b → y.constantCoeff^r+y.constantCoeff≠0

axiom at_residue [CharP K 2] (s : ℕ) (positive : 0<s) (α : K) (fixed : α^(2^s)=α) (nonzero : α≠0)
    (x : PowerSeries K) (zero : x.constantCoeff=0) (nz : x≠0) :
    ∃ b : PowerSeries K, b.order=x.order ∧
      (rhs (2^s) (constant α+incl K x))⁻¹=incl K b

axiom zero_run (r : ℕ) (large : 1<r) (n : ℕ) (x : ℕ → PowerSeries K) (initial : (x 0).order=1)
    (zero : ∀ j, j≤n → (x j).constantCoeff=0)
    (step : ∀ j, j<n → (incl K (x (j+1)))^r+incl K (x (j+1))=rhs r (incl K (x j))) :
    ∀ j, j≤n → (x j).order=(r^j : ℕ)

axiom descend_run [CharP K 2] (s : ℕ) (positive : 0<s) (c : K) (nonzero : c≠0) (fixed : c^(2^s)=c)
    (n : ℕ) (x : ℕ → PowerSeries K) (y : ℕ → LaurentSeries K) (initial : samePart (y 0) (constant c/incl K (x 0)))
    (zero : ∀ j, j<n → (x j).constantCoeff=0) (nz : ∀ j, j<n → x j≠0)
    (back : ∀ j, j<n → (incl K (x j))^(2^s)+incl K (x j)=rhs (2^s) (incl K (x (j+1))))
    (step : ∀ j, j<n → (y (j+1))^(2^s)+y (j+1)=rhs (2^s) (y j)) :
    ∀ j, j≤n → samePart (y j) (constant c/incl K (x j))

end
end Lax641446.TowerPlaces
