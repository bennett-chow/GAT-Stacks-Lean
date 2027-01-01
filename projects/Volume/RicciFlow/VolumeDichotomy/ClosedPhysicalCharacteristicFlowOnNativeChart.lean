/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSmoothCoveredChartExtensionOnTimeBand
import RicciFlow.VolumeDichotomy.ClosedCharacteristicFlowInOverlappingCharts
import DifferentialGeometry.Geometry.Operator.Pullback

/-! # The actual physical characteristic and its chart suspension have the same local flow -/
noncomputable section
open Set Filter Function Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The global physical flow and the local suspension agree on one space-time box around
each initial point. The same comparison holds for all nearby initial points, so the
fixed-time endpoint maps can be differentiated in their spatial variables. -/
theorem physical_characteristic_flow_agrees_with_native_chart_suspension {I : Set ℝ}
    {S : MetricFlow.{u} I} {H : ℝ≥0} (conc : S.IsHConcentrated H)
    {A : Set S.RegularChart} {n : ℕ} (φ : S.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
    (V : Opens φ.Carrier) {l a b u : ℝ} (la : l < a) (ab : a ≤ b) (bu : b < u)
    (band : Ioo l u ⊆ φ.toRegularPartChart.interiorTimeDomain) (f : ℝ → φ.Carrier → ℝ)
    (sf : ∀ q ∈ Ioo a b, ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (f q)) :
    let J := (𝓘(ℝ)).prod (𝓡 φ.dim)
    let C := coveredSpacetimeModel n
    let X := CoveredRegularSpacetime S A n
    letI : IsManifold C ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let χ := φ.toCoveredRegularSpacetime hφ hn
    ∀ (Z : (p : X) → TangentSpace C p)
      (_ : ContMDiff C C.tangent 1 (fun p => (⟨p, Z p⟩ : TangentBundle C X)))
      (_ : ∀ p, Z (χ p) = mfderiv J C χ p (1,-gradientFun (φ.metric p.1) (f p.1) p.2))
      (Y : (p : ℝ × V) → TangentSpace J p)
      (_ : ContMDiff J J.tangent ∞ (fun p => (⟨p, Y p⟩ : TangentBundle J (ℝ × V))))
      (_ : ∀ p, (Y p).1 = 1)
      (_ : ∀ q ∈ Icc a b, ∀ x : V, (Y (q,x)).2 =
        -gradientFun ((φ.metric q).restrictOpen V) (fun y : V => f q y.val) x),
      ∃ e : ℝ × V → X, ContMDiff J C ∞ e ∧
        (∀ q (hq : q ∈ Ioo a b) (x : V),
          e (q,x) = χ (⟨q,band ⟨la.trans hq.1,hq.2.trans bu⟩⟩,x.val)) ∧
        ∀ (p : ℝ × V), p.1 ∈ Ioo a b → ∃ (U : Opens (ℝ × V)) (d₁ d₂ : ℝ),
          p ∈ U ∧ (0 : ℝ) ∈ Ioo d₁ d₂ ∧ ∀ x ∈ U, ∀ τ ∈ Ioo d₁ d₂,
            τ ∈ maximalIntegralCurveInterval Y x ∧ (maximalIntegralCurve Y x τ).1 ∈ Ioo a b ∧
            τ ∈ maximalIntegralCurveInterval Z (e x) ∧
            maximalIntegralCurve Z (e x) τ = e (maximalIntegralCurve Y x τ) := by
  intro J C X χ Z sZ physical Y sY clock velocity
  let : IsManifold C ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  obtain ⟨e,se,chart⟩ := exists_smooth_covered_chart_realization_on_time_band conc φ hφ hn
    V la ab bu band
  refine ⟨e,se,fun q hq x => (chart q hq x).1,?_⟩
  let W : Opens (ℝ × V) := ⟨Prod.fst ⁻¹' Ioo a b,isOpen_Ioo.preimage continuous_fst⟩
  have carry (p : ℝ × V) (hp : p ∈ W) : mfderiv J C e p (Y p) = Z (e p) := by
    obtain ⟨q,x⟩ := p
    have hq : q ∈ Ioo a b := hp
    let s : φ.toRegularPartChart.interiorTimeDomain := ⟨q,band ⟨la.trans hq.1,hq.2.trans bu⟩⟩
    have atChart := chart q hq x
    rw [atChart.2,atChart.1,physical]
    apply congrArg (mfderiv J C χ (s,x.val))
    apply Prod.ext (clock (q,x))
    rw [velocity q (Ioo_subset_Icc_self hq) x,map_neg,
      gradientFun_restrictOpen (φ.metric q) V (f q) x ((sf q hq).mdifferentiableAt (by simp))]
    simp only [restrictOpenTangentField_apply]
    rw [DifferentialGeometry.mfderiv_subtype_val (I := 𝓡 φ.dim) V x]
    rfl
  intro p hp
  exact maximal_characteristic_flow_agrees_in_chart_near_pole Y Z sY sZ e W
    (se.of_le (by simp)).contMDiffOn carry ⟨p,hp⟩

end RicciFlow.VolumeDichotomy
