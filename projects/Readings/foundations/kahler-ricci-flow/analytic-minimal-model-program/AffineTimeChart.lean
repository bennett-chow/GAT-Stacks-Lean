/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ChartDisks
import RicciFlow.Analysis.Elliptic.RegularTimeStep
import RicciFlow.Analysis.Elliptic.StaticDisk

/-! # One choice of coordinates for an affine family of forms -/

open Real Set
open scoped ContDiff ComplexOrder

namespace MeasureTheory.RegularMassChart

variable {X Y : Type*} {n : ℕ} {C : RegularMassChart X Y n}
  {B : X → Matrix (Fin n) (Fin n) ℂ} {b : ℝ} {F D : ℝ × X → ℝ} {R ℓ : X → ℝ}

/-- Vary the background while using the same charts and inclusion. -/
noncomputable def atTime (C : RegularMassChart X Y n)
    (B : X → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : RegularMassChart X Y n :=
  {C with background := fun x => C.background x + t • B x}

/-- Twice the logarithm of the density relative to exp R.
The top coefficient includes the dimension factorial. -/
noncomputable def volumeSpeed (C : RegularMassChart X Y n) (R u : X → ℝ) (x : X) : ℝ :=
  2 * (log (C.spatialMatrix u x).topCoefficient - R x)

/-- Separate the determinant from the density in a fixed frame. -/
theorem volumeSpeed_eq {u : X → ℝ} {x : X} (pos : (C.spatialMatrix u x).PosDef)
    (R : X → ℝ) :
    C.volumeSpeed R u x = 2 * log (C.spatialMatrix u x).det.re -
      2 * (R x - log n.factorial) := by
  have hp := (Complex.lt_def.mp pos.det_pos).1
  simp only [volumeSpeed, Matrix.topCoefficient, Fintype.card_fin]
  rw [log_mul (by positivity) hp.ne']
  ring

/-- The prescribed scalar equation and spatial regularity on the open
time interval. Time differentiability is recorded by HasRegularTimes. -/
structure HasAffineEquation (C : RegularMassChart X Y n)
    (B : X → Matrix (Fin n) (Fin n) ℂ) (b : ℝ) (R : X → ℝ) (F D : ℝ × X → ℝ) : Prop where
  smooth : ∀ t ∈ Ioo 0 b, ∀ x, ContDiffAt ℝ ∞ ((fun y => F (t, y)) ∘ C.chart x) 0
  positive : ∀ t ∈ Ioo 0 b, ∀ x, ((C.atTime B t).spatialMatrix (fun y => F (t, y)) x).PosDef
  rate : ∀ t ∈ Ioo 0 b, ∀ x, D (t, x) = (C.atTime B t).volumeSpeed R (fun y => F (t, y)) x

/-- The scalar implicit equation gives all the disk tests used in the
finite-grid comparison, with the pole in the class at the restart. -/
theorem HasAffineEquation.timeStep (eq : C.HasAffineEquation B b R F D)
    (recen : C.HasRecentering) {a r t : ℝ} {u v : X → ℝ}
    (pl : ∀ x, ContDiffAt ℝ ∞ (ℓ ∘ C.chart x) 0)
    (pole : ∀ x, ((C.atTime B a).spatialMatrix ℓ x).PosSemidef)
    (sm : ∀ x, ContDiffAt ℝ ∞ (v ∘ C.chart x) 0)
    (pv : ∀ x, ((C.atTime B t).spatialMatrix v x).PosDef)
    (step : ∀ x, v x - u x = (t - r) * (C.atTime B t).volumeSpeed R v x) :
    Complex.HasRegularTimeStep n b a r t F D ℓ u v := by
  intro x
  have disks (s : ℝ) (v : X → ℝ) := HasRecentering.disks (u := v) (C := C.atTime B s) recen
  refine ⟨fun w z => C.chart x (z • star w), C.background x, B x, _, _,
    2 * (R x - log n.factorial), fun _ => by simp [C.centered], pole x, pv x,
    disks a _ pl x, disks t _ sm x, ?_, ?_⟩
  · rw [step x, volumeSpeed_eq (pv x)]
  intro s hs
  exact ⟨_, eq.positive s hs x, disks s _ (eq.smooth s hs) x,
    (eq.rate s hs x).trans (volumeSpeed_eq (eq.positive s hs x) R)⟩

/-- Use the very same density for the lower time barrier. -/
theorem HasAffineEquation.staticForms (eq : C.HasAffineEquation B b R F D)
    (recen : C.HasRecentering) {a t m : ℝ} {w : X → ℝ} (ha : a ∈ Ioo 0 b) (ht : t ∈ Ioo 0 b)
    (pl : ∀ x, ContDiffAt ℝ ∞ (ℓ ∘ C.chart x) 0)
    (pole : ∀ x, ((C.atTime B a).spatialMatrix ℓ x).PosSemidef)
    (sm : ∀ x, ContDiffAt ℝ ∞ (w ∘ C.chart x) 0)
    (pw : ∀ x, ((C.atTime B b).spatialMatrix w x).PosDef)
    (lo : ∀ x, m ≤ (C.atTime B b).volumeSpeed R w x) :
    Complex.HasStaticTimeForms n a t b m F D w ℓ := by
  intro x
  have disks (s : ℝ) (v : X → ℝ) := HasRecentering.disks (u := v) (C := C.atTime B s) recen
  refine ⟨fun v z => C.chart x (z • star v), C.background x, B x, _, _, _, _,
    2 * (R x - log n.factorial), fun _ => by simp [C.centered],
    (eq.positive a ha x).posSemidef, pole x, eq.positive t ht x, pw x,
    disks a _ (eq.smooth a ha) x, disks a _ pl x, disks b _ sm x, disks t _ (eq.smooth t ht) x,
    (lo x).trans_eq (volumeSpeed_eq (pw x) R), ?_⟩
  exact (eq.rate t ht x).trans (volumeSpeed_eq (eq.positive t ht x) R)

end MeasureTheory.RegularMassChart
