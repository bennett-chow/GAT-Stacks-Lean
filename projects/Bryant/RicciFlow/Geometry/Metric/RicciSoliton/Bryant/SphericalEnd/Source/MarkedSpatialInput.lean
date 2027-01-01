/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedMarkedCylinder
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TransverseSmoothInput

/-! # Original-metric whole-link convergence and Hamilton normalization

A single cofinally based sequence of smooth marked round cylindrical slabs,
in addition to pointed scalar-radius charts at every escaping sequence,
suffices. The asymptotic orientation of the potential is proved from the
metric sequence and the soliton equation.
-/
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open BryantLaw
namespace BryantBlueprint
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S" => RoundLink
local notation "V" => E₃ × ℝ
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- Marked smooth convergence of a sequence of rescaled spatial metrics to a round
cylinder. The centers here are the marked images of a fixed point of the model. -/
structure MarkedRoundCylinderConvergence (g : SmoothRiemannianMetric I₄ M) where
  chart : ℕ → PartialDiffeomorph P I₄ (S × ℝ) M ∞
  contains_slabs : ∀ B : ℝ, 0 < B → ∀ᶠ n in atTop, univ ×ˢ Icc (-B) B ⊆ (chart n).source
  scale : ℕ → ℝ
  scale_pos : ∀ n, 0 < scale n
  scale_zero : Tendsto scale atTop (𝓝 0)
  angle : S
  linkScale : ℝ
  linkScale_pos : 0 < linkScale
  gram : ∀ (a : E₃ → S) (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a), ∀ i j,
    MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
      (fun n => SphericalEnd.markedProductGram g (chart n) (scale n) a i j)
      (chartGramOnE (SphericalEnd.roundPatchMetric linkScale linkScale_pos a ha) 0 i j)

/-- Smooth convergence of the actual marked Gram entries on an axial window.
Larger windows are used for the ambient center-ball capture in a neck sweep. -/
def MarkedRoundCylinderConvergence.GramOn {g : SmoothRiemannianMetric I₄ M}
    (D : MarkedRoundCylinderConvergence g) (A : ℝ) : Prop :=
  ∀ (a : E₃ → S) (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a), ∀ i j,
    MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-A) A)
      (fun n => SphericalEnd.markedProductGram g (D.chart n) (D.scale n) a i j)
      (chartGramOnE (SphericalEnd.roundPatchMetric D.linkScale D.linkScale_pos a ha) 0 i j)

/-- A marked smooth cylindrical sequence whose physical centers escape in the specified filter. -/
structure MarkedRoundCylinderSequence (g : SmoothRiemannianMetric I₄ M) (L : Filter M)
    extends MarkedRoundCylinderConvergence g where
  center_escapes : Tendsto (fun n => chart n (angle,0)) atTop L

namespace MarkedRoundCylinderSequence
variable {g : SmoothRiemannianMetric I₄ M} {L : Filter M} (D : MarkedRoundCylinderSequence g L)

/-- A constant rescaling divides the spatial length scales by the square
root of the metric factor, keeping the actual pulled-back Gram entries. -/
def rescale {d : ℝ} (hd : 0 < d) : MarkedRoundCylinderSequence (scaleMetric d hd g) L where
  chart := D.chart
  contains_slabs := D.contains_slabs
  scale n := D.scale n / Real.sqrt d
  scale_pos n := div_pos (D.scale_pos n) (Real.sqrt_pos.mpr hd)
  scale_zero := by
    simpa only [zero_div] using D.scale_zero.div_const (Real.sqrt d)
  angle := D.angle
  center_escapes := D.center_escapes
  linkScale := D.linkScale
  linkScale_pos := D.linkScale_pos
  gram a ha i j := by
    have he (n : ℕ) : SphericalEnd.markedProductGram (scaleMetric d hd g) (D.chart n)
        (D.scale n / Real.sqrt d) a i j =
        SphericalEnd.markedProductGram g (D.chart n) (D.scale n) a i j := by
      funext z
      simp only [SphericalEnd.markedProductGram,scaleMetric_inner,div_pow,Real.sq_sqrt hd.le]
      field_simp
    simp only [he]
    exact D.gram a ha i j

variable [T3Space M] [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯}

include D in
/-- Whole transverse collars for the untranslated original potential follow
from a spatial metric sequence and any positive Hamilton normalization. -/
theorem cofinal_necks_of_normalization {d k : ℝ} {hd : 0 < d}
    (hs : PositiveSolitonChart (scaleMetric d hd g) (f - ContMDiffMap.const k))
    (hf : Tendsto (f : M → ℝ) L atTop) : HasCofinalTransverseSphericalNecks f := by
  let E := D.rescale hd
  let q : C^∞⟮I₄, M; ℝ⟯ := f - ContMDiffMap.const k
  have hh : Tendsto (fun n => q (E.chart n (E.angle,0))) atTop atTop :=
    tendsto_atTop_add_const_right _ (-k) (hf.comp E.center_escapes)
  have h := SphericalEnd.cofinal_necks_of_marked_cylinder hs E.chart E.contains_slabs E.scale
    E.scale_pos E.scale_zero E.angle E.linkScale E.linkScale_pos E.gram hh
  have he : (fun x : M => q x - -k) = f := by
    funext x
    change f x + -k - -k = f x
    ring
  exact he ▸ h.sub_const (-k)

end MarkedRoundCylinderSequence
variable [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
    {f : C^∞⟮I₄, M; ℝ⟯}

/-- The smooth spherical-end contract from purely metric source convergence:
all-center local jets and one whole-link marked cylinder sequence. -/
def SmoothSphericalEndInput.ofSpatialCylinderLimits
    (hlocal : SmoothCylindricalModel g f → HasSubsequentialScalarCylinderCharts g (cocompact M) id)
    (hmarked : SmoothCylindricalModel g f →
      Nonempty (MarkedRoundCylinderSequence g (cocompact M))) :
    SmoothSphericalEndInput g f := by
  apply SmoothSphericalEndInput.ofTransverseNecksAndScalarCylinderCharts hlocal
  intro H
  let : ConnectedSpace M := H.connected
  let : NoncompactSpace M := H.noncompact
  obtain ⟨hpos,hco⟩ := H.raw_of_scalar_cylinder_charts (hlocal H)
  obtain ⟨p,C,hC,_,_,hn⟩ := exists_normalized_steady H.complete H.steady
    (positive_scalar_of_positive_end H.steady hpos) hco
  exact (hmarked H).some.cofinal_necks_of_normalization hn.toChart hco

end BryantBlueprint
