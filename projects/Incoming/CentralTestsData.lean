/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing comparison.
-/
import CentralTestsMeasures
import RicciFlow.Analysis.Elliptic.RegularTrajectory

/-! # The three measure inputs for the outgoing test construction

Use the smooth volume law for the prescribed positive flow and for the
segment joining the initial datum to the first elliptic output at T.
The only variation of the mean tests is their background correction.
-/

open Set Real MeasureTheory
open scoped ContDiff ComplexOrder ENNReal

namespace MMPCheck

variable {G S I E : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace S] [MeasurableSpace S] [T2Space S] [BorelSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {C : RegularMassChart G S n} {σ μ : Measure G} {r : G → ℝ}

/-- The pointwise log-volume equation gives the measure equation on
the common open, using the given smooth representative there. -/
theorem central_prescribed_measure {P : Set (G → ℝ)} {m : (G → ℝ) → Measure G}
    {A : I → LeviMean S} {F D : G → ℝ}
    (model : C.HasStokesModel E A σ P m) (frame : C.HasVolumeFrame σ μ r)
    (regular : F ∈ C.regularOutputs A) (rate : ∀ x, D x = C.volumeSpeed r F x) :
    F ∈ P ∧ m F = μ.withDensity (fun x => ENNReal.ofReal (exp (D x / 2))) := by
  have mem : F ∈ P := by
    obtain ⟨sm, _, f, cf, rep, strict⟩ := regular
    rw [rep] at sm ⊢
    exact (model.volume _ cf strict sm).1
  have density := frame.logDensity model regular
  let _ : IsFiniteMeasure (m F) := ⟨lt_top_iff_ne_top.mpr (model.disks.finite _ mem)⟩
  refine ⟨mem, ?_⟩
  rw [funext rate]
  exact eq_of_open_masses fun U hu => density.2 U (subset_univ _) hu

/-- Obtain the prescribed measure, the uniform total mass estimate
and the lower interpolation used by tests_of_central_steps. -/
theorem central_test_measures [SigmaCompactSpace G] [CompactSpace S]
    [FiniteDimensional ℝ E] [μ.IsOpenPosMeasure]
    {B : G → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean S} {p : I → ℝ}
    {P : ℝ → Set (G → ℝ)} {m : ℝ → (G → ℝ) → Measure G}
    {F D : ℝ → G → ℝ} {T b : ℝ} (ht : 0 < T) (stop : T < b)
    (steps : C.HasInteriorSteps B b E A σ μ r P m)
    (eq : C.HasAffineEquation B b r (Function.uncurry F) (Function.uncurry D))
    (proper : ∀ s ∈ Ioc 0 T, ∃ u : S → ℝ, Continuous u ∧ F s = u ∘ C.inclusion ∧
      ∀ y ∈ range C.inclusion, HasStrictMeans (A s) y u)
    (aff : ∀ s ∈ Ioc 0 T, A s = fun i => { A T i with
      background := (1 - s / T) * p i + s / T * (A T i).background })
    {f : S → ℝ} (cf : Continuous f) (rep : F 0 = f ∘ C.inclusion)
    (entry : (C.atTime B T).HasInteriorApproximation (A T) σ μ T f)
    (weak : ∀ y ∈ range C.inclusion,
      HasMeanBoundAt (fun i => { A T i with background := p i }) 0 y f)
    (sf : ∀ x, ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0)
    (pf : ∀ x, (C.spatialMatrix (f ∘ C.inclusion) x).PosSemidef) :
    (∀ s ∈ Ioc 0 T, F s ∈ P s ∧
      m s (F s) = μ.withDensity (fun x => ENNReal.ofReal (exp (D s x / 2)))) ∧
    ∃ M : ℝ, (∀ s ∈ Ioc 0 T, (m s (F s)).real univ ≤ M) ∧
      ∀ w, SolvesExponentialStep (P T) (m T) μ T (F 0) w → ∀ s ∈ Ioc 0 T,
        let v := fun x => (1 - s / T) * F 0 x + s / T * w x
        v ∈ P s ∧ ENNReal.ofReal ((s / T) ^ n) • m T w ≤ m s v := by
  have inside (s : ℝ) (hs : s ∈ Ioc 0 T) : s ∈ Ioo 0 b := ⟨hs.1, hs.2.trans_lt stop⟩
  have model (s : ℝ) (hs : s ∈ Ioc 0 T) := steps.model s (inside s hs)
  have flow (s : ℝ) (hs : s ∈ Ioc 0 T) : F s ∈ P s ∧
      m s (F s) = μ.withDensity (fun x => ENNReal.ofReal (exp (D s x / 2))) := by
    have hi := inside s hs
    refine central_prescribed_measure (model s hs) (steps.frame s hi) ?_ (eq.rate s hi)
    exact ⟨eq.smooth s hi, eq.positive s hi, proper s hs⟩
  have hT : T ∈ Ioc 0 T := ⟨ht, le_rfl⟩
  obtain ⟨w, sol, reg, _⟩ := entry.regular_step (model T hT) (steps.frame T (inside T hT)) ht cf
  obtain ⟨low, high⟩ := central_affine_measures ht model aff cf weak sf pf reg
  refine ⟨flow, _, fun s hs => high s hs _ (flow s hs).1, ?_⟩
  rw [rep]
  intro v hv
  have same := hv.unique sol (model T hT).disks.moments.fixed ht
    (cf.comp (model T hT).inducing.continuous).measurable
  rw [same]
  exact low

end MMPCheck
