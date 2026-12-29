import Lax641446.ConjunctionWriters

/-!
---
title: Computing the primary sample and every fresh replacement
type: construction
---
Use a common mode index for all formulas. The vertical, ordered,
and amplitude cases all have uniform public seeds. The primary reader
and both fresh readers return the full programs of a single presentation.
-/
namespace Lax641446.FreshWriters
open Lax641446.GapReduction Lax641446.DemandWriters Lax641446.QuestionWriters
open Lax641446.ExteriorSelection Lax641446.PrimitiveFamily Lax641446.PrimitiveWriters
open Lax641446.ScoreTestParameters Lax641446.PrimaryWriters Lax641446.ScorePathMenu
open Lax641446.FourCalibration
noncomputable section
open scoped Classical
variable {b k n t o c : ℕ} {ar : Fin n → ℕ}

abbrev Key (t o c : ℕ) :=
  Option (Fin (c+1) → Fin t) ⊕ (((Fin o × (Fin c → Fin t)) × Bool) ⊕ Bool)

def key {M : Tests b} (et : M.system.types=t) (eo : M.system.orders=o) (ec : M.context=c) :
    Mode M → Key t o c :=
  cast (by subst t o c; rfl)

def Ready (D : Draws k) (R : Key t o c → Draws k × Draws k) (M : Tests b) (x : BitString) :=
  ∃ (et : M.system.types=t) (eo : M.system.orders=o) (ec : M.context=c),
    Single D x (Lax641446.WidthThreshold.vertical M none) ∧
    ∀ m, Joint (R (key et eo ec m)).1 (R (key et eo ec m)).2 x (Lax641446.ScorePathMenu.draw M m)

axiom menu (F : Draws 4) (ht : 0<t) (V : Fin t → Draws k) (U : Fin o → Draws k × Draws k) (c : ℕ) :
    ∃ (P : Draws ((c+1)*k)) (R : Key t o c → Draws ((c+1)*k) × Draws ((c+1)*k)),
      ∀ {b : ℕ} (M : Tests b) (x : BitString), M.context=c → F.bits x=b →
        (∀ h : Nonempty (Fin M.system.types), M.system.mix=uniform _ h) →
        Covers V M.system x → Pairs U M.system x → Ready P R M x

def Public {C : Common} {mix lo up bd : ℝ} {F : Formula} (P : Draws C.queries)
    (R : Key t o c → Draws C.queries × Draws C.queries) (E : Presentation C mix lo up bd F) :=
  ∃ (et : E.M.system.types=t) (eo : E.M.system.orders=o) (ec : E.M.context=c),
    Reads P (encodeFormula F) E.publicSeeds.primary ∧
    ∀ m, Reads (R (key et eo ec m)).1 (encodeFormula F) (fun i => (E.publicSeeds.fresh m i).1) ∧
      Reads (R (key et eo ec m)).2 (encodeFormula F) (fun i => (E.publicSeeds.fresh m i).2)

axiom programs {C : Common} {mix lo up bd : ℝ} (D : Draws 4) (T : ∀ i, Draws (ar i))
    (room : 8≤k) (pos : ∀ i, 0<ar i) (fit : ∀ i, ar i≤k) (len : C.queries=C.length*k)
    (E : ∀ F, Presentation C mix lo up bd F) (h : ∀ F, Inputs D T (E F).D (encodeFormula F)) :
    ∃ (P : Draws C.queries)
      (R : Key (Fintype.card (Node n ar)) (Fintype.card (Arrow n ar)) (C.length-1) →
        Draws C.queries × Draws C.queries)
      (E' : ∀ F, Presentation C mix lo up bd F),
      ∀ F, Public P R (E' F) ∧ (E' F).bits=(E F).bits

end
end Lax641446.FreshWriters
