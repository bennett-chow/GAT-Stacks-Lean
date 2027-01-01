import IndexTheory.Connection.LeviCivitaAlong
import IndexTheory.Geometry.UnitSphereConnection

/-! # The structural equation for the tautological derivative -/

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.MetricUnitTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
local notation "SFiber" => (Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

/-- The actual tautological covariant differential in a fixed sphere chart. -/
def tautologicalCovariantDerivativeChart (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) (z : SFiber) : SFiber →L[ℝ] E :=
  leviCivitaDifferentialAlongInChart g (base p)
    (fun y => base ((extChartAt SModel p).symm y))
    (fun y => vec ((extChartAt SModel p).symm y)) z

/-- These coefficients are the existing tautological derivative pulled back
through the actual sphere chart, not an independent formal one-form. -/
theorem tautologicalCovariantDerivativeChart_apply
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g)
    {z : SFiber} (hz : z ∈ (extChartAt SModel p).target) (X : SFiber) :
    tautologicalCovariantDerivativeChart g p z X =
      trivToE (I := I) (base p) (base ((extChartAt SModel p).symm z))
        (tautologicalCovariantDerivative g ((extChartAt SModel p).symm z)
          (mfderiv SModel SModel (extChartAt SModel p).symm z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm X))) := by
  have hq := ((contMDiffOn_extChartAt_symm (I := SModel) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z ((inclusion g).contMDiff.mdifferentiable (by simp) _) hq
  change trivToE (I := I) (base p) _
    ((LeviCivita g).connector _
      (mfderiv SModel I.tangent ((inclusion g) ∘ (extChartAt SModel p).symm) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm X))) = _
  rw [hc]
  rfl

/-- `Dθ = π*R · u` in a centered sphere chart, for the actual Levi–Civita
connection and the actual tautological section. -/
theorem tautologicalCovariantDerivativeChart_curvature
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (X Y : SFiber) :
    connectionFormExteriorDerivative
        (pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p))
          (fun z => extChartAt I (base p) (base ((extChartAt SModel p).symm z))))
        (tautologicalCovariantDerivativeChart g p) (extChartAt SModel p p) X Y =
      centeredChartTangentEquiv (I := I) (base p)
        (riemannOp (cov := LeviCivita g) (base p)
          (mfderiv SModel I (projection g) p
            ((centeredChartTangentEquiv (I := SModel) p).symm X))
          (mfderiv SModel I (projection g) p
            ((centeredChartTangentEquiv (I := SModel) p).symm Y)) (vec p)) := by
  let q := (extChartAt SModel p).symm
  let z := extChartAt SModel p p
  have hq0 : q z = p := (extChartAt SModel p).left_inv (mem_extChartAt_source p)
  have hq : ContMDiffAt SModel SModel 2 q z :=
    (contMDiffOn_extChartAt_symm (I := SModel) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
  have hσ : ContMDiffAt SModel I.tangent 2 ((inclusion g) ∘ q) z :=
    ((inclusion g).contMDiff.of_le (by simp)).contMDiffAt.comp z hq
  have h := leviCivitaDifferentialAlongInChart_curvature g
    (q := fun y => base (q y)) (σ := fun y => vec (q y)) hσ X Y
  have hdq (U : SFiber) :
      mfderiv SModel SModel q z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm U) =
        (tangentSpaceModelContinuousLinearEquiv (I := SModel) (q z)).symm U := by
    have hd := mfderivWithin_range_extChartAt_symm (I := SModel) (x := p)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
    have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm U)) hd
    convert hv using 1
    rfl
  have hb := mfderiv_comp z ((projection g).contMDiff.mdifferentiable (by simp) _)
    (hq.mdifferentiableAt (by norm_num))
  have hback (U : SFiber) :
      mfderiv SModel I (fun y => base (q y)) z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm U) =
        mfderiv SModel I (projection g) p
          ((centeredChartTangentEquiv (I := SModel) p).symm U) := by
    have hp := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm U)) hb
    change mfderiv SModel I (fun y => base (q y)) z _ =
      mfderiv SModel I (projection g) (q z)
        (mfderiv SModel SModel q z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm U)) at hp
    rw [hdq] at hp
    have hh : centeredChartTangentEquiv (I := SModel) p =
        tangentSpaceModelContinuousLinearEquiv (I := SModel) p := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact centeredChartTangentEquiv_apply p v
    rw [hh]
    exact hp.trans (by rw [hq0])
  rw [hback X, hback Y] at h
  simp only [hq0] at h
  convert h using 1 <;> first | (erw [hq0]) | rfl

end DifferentialGeometry.MetricUnitTangent
