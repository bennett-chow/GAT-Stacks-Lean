/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarCovariantTensor
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

/-! # Linearity of genuine finite scalar covariant tensors -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
namespace FiniteCovariantComponents
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)

private def smoothScalarFieldLM : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Tensor0SField (I := I) (M := M) ∞ 0 where
  toFun f := Tensor0SField.fromScalarField ∞ f f.contMDiff
  map_add' f h := by
    apply DFunLike.ext
    intro x
    apply tensor0SSpace_ext
    intro v
    simp only [Tensor0SField.fromScalarField_apply, ContMDiffSection.coe_add,
      Pi.add_apply, Tensor0SSpace.add_apply, ContMDiffMap.coe_add]
  map_smul' a f := by
    apply DFunLike.ext
    intro x
    apply tensor0SSpace_ext
    intro v
    simp only [Tensor0SField.fromScalarField_apply, ContMDiffSection.coe_smul,
      Pi.smul_apply, Tensor0SSpace.smul_apply, ContMDiffMap.coe_smul, RingHom.id_apply]

private def smoothTensorLM (g : SmoothRiemannianMetric I M) (m : ℕ) (x : M) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Tensor0SSpace (0 + m) I x where
  toFun f := iterCov g 0 (smoothScalarFieldLM f) m x
  map_add' f h := by rw [map_add, iterCov_add]; rfl
  map_smul' a f := by rw [map_smul, DifferentialGeometry.Geometry.Tensor.iterCov_smul]; rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem scalar_chart_contDiffAt {m : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (x : M) :
    ContDiffAt ℝ m (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))

/-- The finite intrinsic covariant tensor preserves addition at exactly
its finite order of scalar differentiability. -/
theorem finiteScalarCovariantTensor_add (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (hh : ContMDiff I 𝓘(ℝ, ℝ) m h) (x : M) :
    finiteScalarCovariantTensor g m (f + h) (hf.add hh) x =
      finiteScalarCovariantTensor g m f hf x + finiteScalarCovariantTensor g m h hh x := by
  let u := scalarJetRepresentative f hf x
  let v := scalarJetRepresentative h hh x
  have he := finiteScalarCovariantTensor_eq_of_jet g m (f + h) (hf.add hh) (u + v) x
  have hj : ∀ k ≤ m, iteratedFDeriv ℝ k (((u + v : C^∞⟮I, M; ℝ⟯) : M → ℝ) ∘
      (extChartAt I x).symm) (extChartAt I x x) =
      iteratedFDeriv ℝ k ((f + h) ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    intro k hk
    change iteratedFDeriv ℝ k
      (((u : M → ℝ) ∘ (extChartAt I x).symm) + ((v : M → ℝ) ∘ (extChartAt I x).symm)) _ =
        iteratedFDeriv ℝ k ((f ∘ (extChartAt I x).symm) + (h ∘ (extChartAt I x).symm)) _
    rw [iteratedFDeriv_add_apply
      (scalar_chart_contDiffAt (u.contMDiff.of_le (by simp)) x)
      (scalar_chart_contDiffAt (v.contMDiff.of_le (by simp)) x),
      iteratedFDeriv_add_apply (scalar_chart_contDiffAt (hf.of_le (by exact_mod_cast hk)) x)
        (scalar_chart_contDiffAt (hh.of_le (by exact_mod_cast hk)) x)]
    rw [scalarJetRepresentative_spec f hf x x (mem_extChartAt_source x) hk,
      scalarJetRepresentative_spec h hh x x (mem_extChartAt_source x) hk]
  rw [he hj]
  exact map_add (smoothTensorLM g m x) u v

/-- The finite intrinsic tensor preserves real scalar multiplication. -/
theorem finiteScalarCovariantTensor_smul (g : SmoothRiemannianMetric I M) (m : ℕ)
    (c : ℝ) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (x : M) :
    finiteScalarCovariantTensor g m (c • f) (contMDiff_const.mul hf) x =
      c • finiteScalarCovariantTensor g m f hf x := by
  let u := scalarJetRepresentative f hf x
  have he := finiteScalarCovariantTensor_eq_of_jet g m (c • f)
    (contMDiff_const.mul hf) (c • u) x
  have hj : ∀ k ≤ m, iteratedFDeriv ℝ k (((c • u : C^∞⟮I, M; ℝ⟯) : M → ℝ) ∘
      (extChartAt I x).symm) (extChartAt I x x) =
      iteratedFDeriv ℝ k ((c • f) ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    intro k hk
    change iteratedFDeriv ℝ k (c • ((u : M → ℝ) ∘ (extChartAt I x).symm)) _ =
      iteratedFDeriv ℝ k (c • (f ∘ (extChartAt I x).symm)) _
    rw [iteratedFDeriv_const_smul_apply (a := c)
      (scalar_chart_contDiffAt (u.contMDiff.of_le (by simp)) x),
      iteratedFDeriv_const_smul_apply (a := c)
        (scalar_chart_contDiffAt (hf.of_le (by exact_mod_cast hk)) x)]
    rw [scalarJetRepresentative_spec f hf x x (mem_extChartAt_source x) hk]
  rw [he hj]
  exact map_smul (smoothTensorLM g m x) c u

/-- The genuine finite covariant tensor is a linear map on actual Cm inputs. -/
def finiteScalarCovariantTensorLM (g : SmoothRiemannianMetric I M) (m : ℕ) (x : M) :
    C^m⟮I, M; ℝ⟯ →ₗ[ℝ] Tensor0SSpace (0 + m) I x where
  toFun f := finiteScalarCovariantTensor g m f f.contMDiff x
  map_add' f h := finiteScalarCovariantTensor_add g m f h f.contMDiff h.contMDiff x
  map_smul' c f := finiteScalarCovariantTensor_smul g m c f f.contMDiff x

end FiniteCovariantComponents
