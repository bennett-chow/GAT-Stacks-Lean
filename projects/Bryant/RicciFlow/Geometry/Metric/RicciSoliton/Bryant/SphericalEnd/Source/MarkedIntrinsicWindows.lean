/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedHeatCenterFamily
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.PullbackJets
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition

/-!
# Intrinsic smooth convergence on a marked cylindrical window

The pulled-back spatial metrics live on the fixed open window of the model
cylinder. Testing their intrinsic covariant convergence under the angular
coordinate map gives all the Gram tests used in center localization.
-/
noncomputable section
open Set Filter Manifold Function Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open RicciFlow.Analysis.Calculus.Compactness
open BryantLaw
namespace BryantBlueprint.SphericalEnd

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "J" => 𝓘(ℝ, V)
local notation "JP" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "Idx" => Fin (Module.finrank ℝ V)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- The entire open cylinder of a given axial width. -/
def cylinderWindow (W : ℝ) : TopologicalSpace.Opens (RoundLink × ℝ) :=
  ⟨univ ×ˢ Ioo (-W) W,isOpen_univ.prod isOpen_Ioo⟩

/-- Actual pullback of the rescaled metric by a pointed chart on a fixed
cylinder window contained in its source. -/
def markedWindowMetric (g : SmoothRiemannianMetric I₄ M) (c : ℝ) (hc : 0 < c)
    (Φ : PartialDiffeomorph JP I₄ (RoundLink × ℝ) M ∞) (W : ℝ)
    (hW : (cylinderWindow W : Set (RoundLink × ℝ)) ⊆ Φ.source) :
    SmoothRiemannianMetric JP (cylinderWindow W) :=
  localPullMetric (scaleMetric (c^2) (sq_pos_of_pos hc) g)
    (fun z : cylinderWindow W => Φ z.val)
    (fun z => IsLocalDiffeomorphAt.comp (K := I₄) (M := cylinderWindow W)
      (N := RoundLink × ℝ) (P := M)
      ((isLocalDiffeomorph_subtype_val (I := JP) (cylinderWindow W)) z)
      (Φ.isLocalDiffeomorphAt JP I₄ ∞ (hW z.property)))

/-- Intrinsic compact smooth convergence of the marked metrics on a fixed window
implies convergence of the ordinary metric components in every angular chart. -/
theorem markedProductGram_of_metric_window (g : SmoothRiemannianMetric I₄ M)
    (Φ : ℕ → PartialDiffeomorph JP I₄ (RoundLink × ℝ) M ∞)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) {k W : ℝ} (hk : 0 < k) (hW : 0 < W) (N : ℕ)
    (hs : ∀ n, (cylinderWindow W : Set (RoundLink × ℝ)) ⊆ (Φ (n + N)).source)
    (hm : let L := cylinderMetric (scaleMetric k hk roundLinkMetric)
      let H := L.restrictOpen (cylinderWindow W)
      MetricCInfConvergenceOnCompacts
        (fun n => markedWindowMetric g (c (n + N)) (hc _) (Φ (n + N)) W (hs n)) H H)
    (a : E₃ → RoundLink) (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) (i j : Idx) :
    MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-W) W)
      (fun n => markedProductGram g (Φ n) (c n) a i j)
      (chartGramOnE (roundPatchMetric k hk a ha) 0 i j) := by
  classical
  let B := cylinderWindow W
  let U : Set V := univ ×ˢ Ioo (-W) W
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  let z₀ : B := ⟨(a 0,0),⟨mem_univ _,neg_lt_zero.mpr hW,hW⟩⟩
  let F := fun y : V => if h : roundPatch a y ∈ B then (⟨roundPatch a y,h⟩ : B) else z₀
  have hEq : EqOn (Subtype.val ∘ F) (roundPatch a) U := fun y hy => by
    have he : roundPatch a y ∈ B := ⟨mem_univ _,hy.2⟩
    simp [F,he]
  have hF : ContMDiffOn J JP ∞ F U := by
    intro y hy
    apply (ContMDiffWithinAt.subtypeVal_comp_iff B F U y).mp
    exact (roundPatch_local a ha).contMDiff.contMDiffOn.congr hEq y hy
  let H := cylinderMetric (scaleMetric k hk roundLinkMetric)
  let G := fun n => markedWindowMetric g (c (n + N)) (hc _) (Φ (n + N)) W (hs n)
  change MetricCInfConvergenceOnCompacts G (H.restrictOpen B) (H.restrictOpen B) at hm
  let : SigmaCompactSpace B := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen JP B.isOpen)
  have htest := hm.pullback_eval hU hF ((chartModelBasis V) i) ((chartModelBasis V) j)
  apply (mapCInfConvergenceOnCompacts_shift_iff _ _ _ N).mp
  apply htest.congr hU
  · intro n y hy
    symm
    let Φ' := fun z : B => Φ (n + N) z.val
    have hgerm : (Φ' ∘ F) =ᶠ[𝓝 y] ((Φ (n + N)) ∘ roundPatch a) :=
      (hEq.eventuallyEq_of_mem (hU.mem_nhds hy)).fun_comp (Φ (n + N))
    have hloc : IsLocalDiffeomorph JP I₄ ∞ Φ' := fun z =>
      IsLocalDiffeomorphAt.comp (K := I₄) (M := B) (N := RoundLink × ℝ) (P := M)
        (isLocalDiffeomorph_subtype_val B z)
        ((Φ (n + N)).isLocalDiffeomorphAt JP I₄ ∞ (hs n z.property))
    have hd (v : V) := mfderiv_comp_apply y ((hloc (F y)).mdifferentiableAt (by simp))
      ((hF.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) v
    change (G n).inner (F y) (mfderiv J JP F y ((chartModelBasis V) i))
      (mfderiv J JP F y ((chartModelBasis V) j)) = _
    refine (localPullMetric_inner (scaleMetric (c (n + N)^2) (sq_pos_of_pos (hc _)) g) Φ' hloc
      (F y) _ _).trans ?_
    rw [scaleMetric_inner]
    change c (n + N)^2 * g.inner ((Φ' ∘ F) y) _ _ = _
    rw [← hd,← hd,hgerm.eq_of_nhds,hgerm.mfderiv_eq (I := J) (I' := I₄)]
    rfl
  · intro y hy
    symm
    let q := roundPatch a
    have hd (v : V) : mfderiv J JP F y v = mfderiv J JP q y v := by
      have h := mfderiv_comp_apply y
        ((contMDiff_subtype_val (I := JP) (U := B) (n := ∞)).mdifferentiableAt (by simp))
        ((hF.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) v
      rw [mfderiv_subtype_val_apply,
        (hEq.eventuallyEq_of_mem (hU.mem_nhds hy)).mfderiv_eq (I := J) (I' := JP)] at h
      exact h.symm
    have hgram : chartGramOnE (roundPatchMetric k hk a ha) 0 i j y =
        (roundPatchMetric k hk a ha).inner y ((chartModelBasis V) i) ((chartModelBasis V) j) := by
      rw [chartGramOnE_def,chartGramMatrix_apply]
      simp only [chartBasisVecFiber,TangentBundle.symmL_model_space]
      rfl
    change (H.restrictOpen B).inner (F y) (mfderiv J JP F y ((chartModelBasis V) i))
      (mfderiv J JP F y ((chartModelBasis V) j)) = _
    rw [hgram]
    refine Eq.trans ?_ (localPullMetric_inner H (roundPatch a) (roundPatch_local a ha) y _ _).symm
    change H.inner ((Subtype.val ∘ F) y) _ _ = _
    rw [hEq hy,hd,hd]

end BryantBlueprint.SphericalEnd
