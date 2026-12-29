import Lax641446.PrimaryWriters

/-!
---
title: Sampling an ordinary bit test and its literal endpoint
type: construction
---
Select an independent uniform answer vector for an ordinary test.
Keep the specified target even when the test rejects it. Both endpoints
of the comparison use this target and the same tuple of query names.
-/
namespace Lax641446.TargetWriters
open Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.DemandWriters
open Lax641446.ExteriorSelection Lax641446.OrdinaryDecoding Lax641446.PrimitiveFamily
open Lax641446.PrefixLaws Lax641446.FourCalibration
noncomputable section
open scoped Classical

variable {k b d l : ℕ}

structure Rule (k l : ℕ) where
  names : Fin l → Option (Fin k)
  test : (Cube k → Bool) → Cube l → Bool

def Rule.apply (f : Rule k l) (P : Program b k) : Program b l :=
  ⟨fun i => (f.names i).bind P.names,f.test P.test⟩

def attach {A : Type} [Fintype A] (f : A → Rule k l) (draw : Fin d → Program b k)
    (s : Fin (d * Fintype.card A)) :=
  let p := finProdFinEquiv.symm s
  (f ((Fintype.equivFin A).symm p.2)).apply (draw p.1)

axiom transform {A : Type} [Fintype A] (D : Draws k) (f : A → Rule k l) :
    ∃ P : Draws l, ∀ {b d : ℕ} (draw : Fin d → Program b k) (x : BitString),
      Reads D x draw → Reads P x (attach f draw)

def raw (T : Test b) (s : Fin T.seeds) : Program b T.arity :=
  ⟨fun j => some (T.query s j),T.passes s⟩

def Sampled {k : ℕ} (D : Draws k) (x : BitString) (T : Test b) :=
  ∃ (ar : T.arity=k) (d : ℕ) (hd : 0<d) (e : Fin d → Fin T.seeds),
    mapLaw (uniform (Fin d) ⟨⟨0,hd⟩⟩) e=T.law ∧
    Reads D x (fun s => ar ▸ raw T (e s))

def pairLaw (hd : 0<d) (u v : Fin d → Program b k) :=
  mapLaw (uniform (Fin d) ⟨⟨0,hd⟩⟩) (fun i => ((u i).eval,(v i).eval))

axiom ordinary (D : Draws k) (room : k≤l) (i : Fin k) :
    ∃ P Q : Draws l, ∀ {b : ℕ} (T : Test b) (x : BitString), Sampled D x T →
      ∃ (ar : T.arity=k) (d : ℕ) (hd : 0<d) (u v : Fin d → Program b l),
        Reads P x u ∧ Reads Q x v ∧
        pairLaw hd u v = mapLaw (ordinaryDraw T)
          (fun z => (T.event z.1 z.2,literal (T.query z.1 (i.cast ar.symm)) (z.2 (i.cast ar.symm))))

end
end Lax641446.TargetWriters
