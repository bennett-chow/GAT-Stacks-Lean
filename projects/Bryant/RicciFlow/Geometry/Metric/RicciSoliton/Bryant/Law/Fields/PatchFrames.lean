/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ChartTests
import DifferentialGeometry.Bundle.Frame

/-! # Simultaneous coordinate and orthonormal frames for the weak equation -/

noncomputable section
open Bundle Set Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Tensor.Coordinates

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M]
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "V₄" => EuclideanSpace ℝ ι
local notation "iso" => toEuclidean (E := Euc 4)
local notation "D" => dirichletTestFields (univ : Set M)
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- At each center there are compact smooth fields and a compact cutoff that,
on an entire closed coordinate ball, give the coordinate frame, an orthonormal
basis, and the constant one, respectively. -/
theorem exists_component_frame_patch (g : SmoothRiemannianMetric I₄ M) (p : M) :
    ∃ (r : ℝ) (χ : C^∞⟮I₄, M; ℝ⟯) (X Y : ι → D),
      0 < r ∧ HasCompactSupport χ ∧
      ∀ z ∈ Metric.closedBall (iso ((extChartAt I₄ p) p)) r,
        let x := componentChartInverse p z
        z ∈ componentChartTarget p ∧ χ x = 1 ∧
        (∀ i, (X i).val x = chartBasisVecFiber (I := I₄) p i x) ∧
        ∃ B : Module.Basis ι ℝ (TangentSpace I₄ x),
          (∀ i, B i = (Y i).val x) ∧
          ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0 := by
  classical
  let e := trivializationAt (Euc 4) (TangentSpace I₄) p
  let b := chartModelBasis (Euc 4)
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hframe := e.isLocalFrameOn_localFrame_baseSet I₄ (⊤ : ℕ∞) b
  obtain ⟨U, hU⟩ := hframe.exists_contMDiffSection_eqOn_nhd e.open_baseSet hp
  let V (i : ι) : Vec := ⟨smoothOrthoFrame g p i, smoothOrthoFrame_isSmooth g p i⟩
  let b₀ : SmoothBumpFunction I₄ p := Classical.choice inferInstance
  let χ : C^∞⟮I₄, M; ℝ⟯ := ⟨b₀, b₀.contMDiff⟩
  let cut (W : Vec) : D := ⟨smoothSmul χ χ.contMDiff W, tsupport b₀, b₀.hasCompactSupport,
    subset_univ _, fun x hx => by
      change b₀ x • W x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]⟩
  have hN : ∀ᶠ x in 𝓝 p, χ x = 1 ∧ x ∈ smoothOrthoOpen (I := I₄) p ∧
      ∀ i, U i x = chartBasisVecFiber (I := I₄) p i x := by
    filter_upwards [b₀.eventuallyEq_one, (smoothOrthoOpen_open (I := I₄) p).mem_nhds
      (mem_smoothOrthoOpen (I := I₄) p), hU, e.open_baseSet.mem_nhds hp] with x hx ho hU' he
    exact ⟨hx, ho, fun i => (hU' i).trans (localFrame_eq_chartBasisVec p he i)⟩
  let c := iso ((extChartAt I₄ p) p)
  have hc : c ∈ componentChartTarget p := ⟨_, (extChartAt I₄ p).map_source
    (mem_extChartAt_source (I := I₄) p), rfl⟩
  have htc : ContinuousAt (componentChartInverse p) c :=
    ((contMDiffOn_chart_symm (I := I₄) p).continuousOn.continuousAt
      ((chartTargetEuclid_isOpen (I := I₄) p).mem_nhds hc))
  have hpc : componentChartInverse p c = p := by
    simp only [c, componentChartInverse, ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I₄ p).left_inv (mem_extChartAt_source (I := I₄) p)
  have ht := htc.tendsto
  rw [hpc] at ht
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((chartTargetEuclid_isOpen (I := I₄) p).mem_nhds hc) (ht hN))
  refine ⟨r, χ, fun i => cut (U i), fun i => cut (V i), hr, b₀.hasCompactSupport, ?_⟩
  intro z hz
  obtain ⟨hz', hone, ho, hX⟩ := hsub hz
  let x := componentChartInverse p z
  let B := (smoothOrtho_local g p).toBasisAt ho
  refine ⟨hz', hone, fun i => ?_, B, fun i => ?_, fun i j => ?_⟩
  · change χ x • U i x = _
    rw [hone, one_smul, hX i]
  · change B i = χ x • V i x
    rw [hone, one_smul]
    exact (smoothOrtho_local g p).toBasisAt_coe ho i
  · change g.inner x (B i) (B j) = _
    rw [(smoothOrtho_local g p).toBasisAt_coe ho i, (smoothOrtho_local g p).toBasisAt_coe ho j]
    exact smoothOrthoFrame_orthonormal g p (interior_subset ho) i j

end BryantBlueprint
