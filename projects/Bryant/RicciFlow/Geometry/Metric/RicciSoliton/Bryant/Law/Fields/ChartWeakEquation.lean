/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ChartIntegrand

/-! # Transporting the global vector equation to a coupled Euclidean test identity -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension DifferentialGeometry.Tensor.Coordinates

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "V₄" => EuclideanSpace ℝ ι
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "μ" => riemannianVolumeMeasure I₄ M
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I₄ M) (q : C^∞⟮I₄, M; ℝ⟯)

/-- The transformed smooth forcing in a local tangent frame. -/
def chartSourceCoeff (p : M) (Q Y : Vec) (z : V₄) : ℝ :=
  let x := componentChartInverse p z
  densityOnEuclid g p z * Real.exp (-q x) * vectorPairing g Q Y x

omit [SigmaCompactSpace M] [T3Space M] in
theorem chartSourceCoeff_contDiffOn (p : M) (Q Y : Vec) :
    ContDiffOn ℝ ∞ (chartSourceCoeff g q p Q Y) (componentChartTarget p) :=
  ((densityOnEuclid_contDiffOn g p).mul (componentChart_contDiffOn p q).neg.exp).mul
    (componentChart_contDiffOn p _)

/-- Every intrinsic weak solution satisfies the transposed scalar principal
system against every compact smooth Euclidean test on an orthonormal patch. -/
theorem distributional_component_equation (Q : Vec) (V : (x : M) → TangentSpace I₄ x)
    (hV : ∀ W : Vec, Measurable (fun x => g.inner x (V x) (W x)))
    (heq : ∀ W : Vec, HasCompactSupport W →
      (∫ x, Real.exp (-q x) * g.inner x (V x) (weightedVectorLaplacian g q W x) ∂μ g) =
        ∫ x, Real.exp (-q x) * g.inner x (Q x) (W x) ∂μ g)
    (p : M) {Ω : Set V₄} (hΩ : IsOpen Ω) (hs : Ω ⊆ componentChartTarget p)
    (X Y : ι → Vec) (hX : ∀ z ∈ Ω, ∀ i, X i (componentChartInverse p z) =
      chartBasisVecFiber (I := I₄) p i (componentChartInverse p z))
    (hY : ∀ z ∈ Ω, ∃ B : Module.Basis ι ℝ (TangentSpace I₄ (componentChartInverse p z)),
      (∀ i, B i = Y i (componentChartInverse p z)) ∧
      ∀ i j, g.inner (componentChartInverse p z) (B i) (B j) = if i = j then 1 else 0)
    (t : ι) {ψ : V₄ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) :
    let Z := chartTestFrame q (Y t)
    let A := fun y i j => weightedInvGramOnEuclid g p i j y
    let u := fun i z => let x := componentChartInverse p z
      g.inner x (V x) (Y i x)
    (∫ z in Ω, u t z * (∑ i, componentPartial i (componentTestFlux A ψ i) z) +
      ∑ i, u i z * ((∑ j, chartFirstCoeff g q p X Z (Y i) j z * componentPartial j ψ z) +
        chartZerothCoeff g q p Z (Y i) z * ψ z)) =
      ∫ z in Ω, chartSourceCoeff g q p Q Z z * ψ z := by
  let Z := chartTestFrame q (Y t)
  let s := componentChartTest p hψ hc (hψΩ.trans hs)
  let W := smoothSmul s s.contMDiff Z
  let L := weightedVectorLaplacianSection g q W
  let K := componentChartInverse p '' tsupport ψ
  have hK : IsCompact K := hc.image_of_continuousOn
    ((contMDiffOn_chart_symm (I := I₄) p).continuousOn.mono (hψΩ.trans hs))
  have hW0 (x : M) (hx : x ∉ K) : W x = 0 := by
    change s x • Z x = 0
    rw [show s x = 0 from image_eq_zero_of_notMem_tsupport (fun hy =>
      hx (componentChartTest_support p hψ hc (hψΩ.trans hs) hy)), zero_smul]
  have hW : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact hK
    (fun x hx => Classical.byContradiction fun hn => hx (hW0 x hn))
  have hL0 (x : M) (hx : x ∉ K) : L x = 0 := weightedVectorLaplacianSection_zero g q W
    (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hW0 y hy)
  let a := fun x : M => Real.exp (-q x)
  have ha : Measurable a := Real.measurable_exp.comp q.contMDiff.continuous.measurable.neg
  let b := fun x => a x * g.inner x (V x) (L x)
  let c := fun x => a x * g.inner x (Q x) (W x)
  have hb := integral_componentChart_on g p hc hψΩ hs (ha.mul (hV L)) (fun x hx => by
    change a x * g.inner x (V x) (L x) = 0
    rw [hL0 x hx, map_zero, mul_zero])
  have hcm : Measurable c := ha.mul (vectorPairing g Q W).contMDiff.continuous.measurable
  have hC := integral_componentChart_on g p hc hψΩ hs hcm (fun x hx => by
    change a x * g.inner x (Q x) (W x) = 0
    rw [hW0 x hx, map_zero, mul_zero])
  have hmass : (∫ x, b x ∂μ g) = ∫ x, c x ∂μ g := by
    simpa only [b, c, a, L, weightedVectorLaplacianSection_apply] using heq W hW
  refine (integral_congr_ae ?_).trans (hb.symm.trans (hmass.trans (hC.trans
    (integral_congr_ae ?_))))
  · filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    obtain ⟨B, hB, ho⟩ := hY z hz
    exact (componentChart_transposed_test g q p X Y t hψ hc (hψΩ.trans hs) (hs hz)
      (hX z hz) B hB ho (V _)).symm.trans (by
        let x := componentChartInverse p z
        change _ = densityOnEuclid g p z * (a x * g.inner x (V x)
          (weightedVectorLaplacianSection g q W x))
        rw [weightedVectorLaplacianSection_apply])
  · filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    let x := componentChartInverse p z
    change densityOnEuclid g p z * (a x * g.inner x (Q x) (s x • Z x)) =
      (densityOnEuclid g p z * a x * g.inner x (Q x) (Z x)) * ψ z
    rw [map_smul, smul_eq_mul, show s x = ψ z from
      componentChartTest_apply p hψ hc (hψΩ.trans hs) (hs hz)]
    ring

end BryantBlueprint
