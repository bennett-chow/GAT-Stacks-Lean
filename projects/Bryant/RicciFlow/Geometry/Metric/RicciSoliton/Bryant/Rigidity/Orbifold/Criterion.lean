/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.MatchedMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.CanonicalVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Reconstruction

/-! # Matched-end Bryant rigidity on a complete four-orbifold

Ju–Viaclovsky's positive mass equality case (Theorem 1.9) supplies Euclidean rigidity
of the modified metric. Comparison, scalar integrability, completeness, zero ADM flux,
and the reconstruction of the original metric and potential are proved here and in the
imported modules. -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold

/-- The external positive mass theorem for any complete orbifold metric on a carrier.
The metric to which it will be applied is constructed inside the rigidity proof. -/
def PositiveMassTheorem (Y : Type*) : Prop :=
  ∀ [MetricSpace Y] [ConnectedSpace Y] [SecondCountableTopology Y] [CompleteSpace Y],
    PositiveMassRigidity Y

variable {X : Type*} [MetricSpace X] [ConnectedSpace X] [SecondCountableTopology X]
  [CompleteSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- A matched spherical end determines the whole normalized soliton, including its
potential, and rules out every nontrivial local stabilizer. -/
theorem matchedCriterion_withVolume (m : BryantModel) (hPM : PositiveMassTheorem X)
    (hs : SolitonEquations g f) (hproper : IsProperMap (f : X → ℝ)) (hmin : ∃ p, f p = 0)
    (hd : ∀ x y, edist x y = g.lengthEDist x y) {μ : Measure X} (hμ : g.HasVolume μ)
    (E : SmoothExterior g f N) {c : ℝ}
    (hm : HasMatchedEnd E.metric E.potential m.polar.scalar m.polar.radius c) :
    Nonempty (ModelIsometry g f m.metric m.potential) := by
  have hB₀ := m.profiles.tip_scalar m.radial
  have hB' := m.profiles.tip_scalar_deriv m.radial
  have hφ := m.profiles.logFactor_smooth
  have hlt := fun (z : ℝ) (hz : 0 < z) => (m.reference.range_pos hz).2
  have hc := E.phase_nonneg hm hs hproper hmin m.reference m.profiles.scalar_smooth hB₀ hB'.deriv
  have hw := E.slide hm hs hproper hmin m.reference m.profiles.scalar_smooth hB₀
  rw [max_eq_right hc] at hw
  let g' := g.conformal (f.massExponent m c)
  let E' := E.shifted m c
  have hsign (x : X) : 0 ≤ g'.scalar x :=
    (hs.scalar_conformal_shift_nonneg_iff hφ hB₀ hB' hlt m.mass_profile_ode hc x).mpr (hw x)
  have hvol := hμ.conformal (f.massExponent m c)
  have hint := E.integrable_shifted_scalar m hs hproper hm hc hvol
  have hdom := hs.edist_le_shifted_lengthEDist hd hφ m.logFactor_mono hc
  have hcpl := g'.complete_dominatedMetric ENNReal.ofReal_ne_top hdom
  obtain ⟨s, e, h₀, hz, he, ht, hf, _, _, hG⟩ := hm
  let χ := (m.massChart h₀ hz).trans e
  let r₀ := m.massRadius (s + c)
  have hsrc : χ.source = {y | r₀ < ‖y‖} := m.massComposite_source h₀ hz e he
  have hcore : IsCompact (E'.composite χ).targetᶜ :=
    E.mass_target_compact m h₀ hz e he ht hproper hs.potential_nonneg
  let Z := E'.euclideanEnd χ r₀ (m.massRadius_pos hz) hsrc hcore
  have hcomp := E'.end_components χ r₀ (m.massRadius_pos hz) hsrc hcore
  let G := fun (i j : Fin 4) (y : V) =>
    chartForm E'.metric χ y (coordinateAxis i) (coordinateAxis j)
  have haxes (i j : Fin 4) : RapidJetDecay (fun y => G i j y - if i = j then 1 else 0) := by
    change RapidJetDecay (fun y => chartForm (m.shiftedMetric E.metric E.potential c)
      ((m.massChart h₀ hz).trans e) y (coordinateAxis i) (coordinateAxis j) -
        if i = j then 1 else 0)
    simpa only [inner_coordinateAxis] using
      m.massChart_metric_rapid h₀ hz e he hf hG (coordinateAxis i) (coordinateAxis j)
  have horder : Z.HasOrder G 2 := order_two_of_rapid haxes r₀
  have hmass := zero_adm_of_rapid haxes
  have heuc : Nonempty (EuclideanIsometry g') := by
    let _ : MetricSpace X := g'.dominatedMetric ENNReal.ofReal_ne_top hdom
    let _ : CompleteSpace X := hcpl
    exact hPM A g' Z _ G
      (fun _ hR => E.mass_image_compact m h₀ hz e he ht hf hproper hs.potential_nonneg hR)
      (fun _ _ => rfl) hvol hcomp ⟨2, by norm_num, horder⟩ hsign hint hmass
  obtain ⟨iso⟩ := heuc
  obtain ⟨hD, hrad⟩ := m.profiles.model_pullback (E := V) m.radial m.smoothA m.unitA m.positiveA
    m.smoothV (fun _ => rfl) (fun _ _ => rfl)
  exact identifies_of_flattening hs hmin hφ m.profiles.scalar_smooth hB₀ hB' hlt
    m.mass_profile_ode hc iso (by simp [RadialModel.flatRadius])
    (m.radial.flatRadius_strictMono m.smoothA m.unitA m.positiveA m.profiles)
    (m.radial.flatRadius_continuous m.smoothA m.positiveA)
    ((m.radial.flatRadius_smooth m.smoothA m.positiveA).of_le (by simp))
    (fun _ hz => m.profiles.flatRadius_derivative m.radial m.smoothA m.unitA m.positiveA hz)
    m.normalized.2.2.2.2.2.1 _ hD hrad

/-- The intrinsic matched-end criterion uses the unique measure determined by the
orbifold metric. No ambient measure is required as input. -/
theorem matchedCriterion (m : BryantModel) (hPM : PositiveMassTheorem X)
    (hs : SolitonEquations g f) (hproper : IsProperMap (f : X → ℝ)) (hmin : ∃ p, f p = 0)
    (hd : ∀ x y, edist x y = g.lengthEDist x y) (E : SmoothExterior g f N) {c : ℝ}
    (hm : HasMatchedEnd E.metric E.potential m.polar.scalar m.polar.radius c) :
    Nonempty (ModelIsometry g f m.metric m.potential) :=
  matchedCriterion_withVolume m hPM hs hproper hmin hd g.hasVolume_volume E hm

end BryantOrbifold
