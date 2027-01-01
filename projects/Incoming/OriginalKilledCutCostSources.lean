/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatCutCost
import OriginalHeatHermitianLimitSources

/-! # Heat on the actual open sublevel -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Local discrepancy of the actual killed path and a continuous-trace
ambient solution with the same initial data. -/
def nativeKilledCutCostContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l B K A : ℝ) (U v : ℝ → M → ℝ)
      (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
    let g := fun t => S.family.metric (c - T + t)
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    0 ≤ K → 0 ≤ A → HasCompactSupport χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
    tsupport (χ : M → ℝ) ⊆ (nativeStrictSublevel ρ l : Set M) →
    nativeKilledMember S c hT ρ l (v 0) B U → nativeHeatComparisonPath S c T B v →
    ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ico 0 T ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, (∀ x, -K ≤ metricScalarAt (g t) x) ∧
      (∫ x, |ΔG (g t) χ x| ∂m t) ≤ A) →
    ∀ b ∈ Ioo 0 T,
      Real.exp (-K * b) * (∫ x, χ x * (U b x - v b x) ^ 2 ∂m b) ≤ b * ((2 * B) ^ 2 * A)

open DifferentialGeometry.Integral.DivergenceTheorem
local notation "II" => 𝓘(ℝ, E)

private lemma local_cost (g : SmoothRiemannianMetric II M)
    (W : TopologicalSpace.Opens M) (χ : C^∞⟮II, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    let η : C^∞⟮II, W; ℝ⟯ := ⟨fun x => χ x, χ.contMDiff.comp contMDiff_subtype_val⟩
    let h := g.restrictOpen W
    (∫ x, |ΔG h η x| ∂riemannianVolumeMeasure II W h) ≤
      ∫ x, |ΔG g χ x| ∂riemannianVolumeMeasure II M g := by
  intro _σ η h
  have he (x : W) : ΔG h η x = ΔG g χ x := by
    have h₁ : laplacian (LeviCivita h) h η x = ΔG h η x := laplacian_levi_eq h η.contMDiff x
    have h₂ : laplacian (LeviCivita g) g χ x = ΔG g χ x := laplacian_levi_eq g χ.contMDiff x
    rw [← h₁, ← h₂]
    exact laplacian_restrictOpen_of_contMDiffAt g W ((χ.contMDiff x).of_le (by simp))
  have hi : Integrable (ΔG g χ) (riemannianVolumeMeasure II M g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (Δ_g_contMDiff g χ).continuous
      (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g χ hs))
  refine le_trans ?_ (setIntegral_le_integral (s := (W : Set M)) hi.abs
    (ae_of_all _ fun x => abs_nonneg _))
  rw [← map_riemannianVolumeMeasure_restrictOpen g W,
    W.isOpenEmbedding'.measurableEmbedding.integral_map]
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun x => congrArg abs (he x)))

/-- Apply interior comparison on the strict domain and transfer the
localized square back to the ambient moving measure. -/
theorem native_killed_cut_cost {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeKilledCutCostContract S := by
  intro hS c T hT hr ρ l B K A U v χ g m hk ha hs hp hχ hu hv hc hA b hb
  let W := nativeStrictSublevel ρ l
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  let SW := solutionOnRestrictOpen S W
  let η : C^∞⟮II, W; ℝ⟯ := ⟨fun x => χ x, χ.contMDiff.comp contMDiff_subtype_val⟩
  have hη : HasCompactSupport η := by
    have hK := Topology.IsInducing.subtypeVal.isCompact_preimage' hs
      (show tsupport (χ : M → ℝ) ⊆ range (Subtype.val : W → M) by
        rw [Subtype.range_coe]; exact hχ)
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal ?_ ((isClosed_tsupport χ).preimage continuous_subtype_val)
    exact fun x hx => subset_tsupport χ hx
  let z := fun t (x : W) => v t x
  have hz : nativeHeatComparisonPath SW c T B z := by
    have hm : ContMDiff (𝓘(ℝ, ℝ).prod II) (𝓘(ℝ, ℝ).prod II) ∞
        (fun p : ℝ × W => (p.1, (p.2 : M))) :=
      contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
    refine ⟨hv.1.comp hm.contMDiffOn (fun _ h => ⟨h.1, mem_univ _⟩), fun t ht =>
      ⟨(hv.2 t ht).1.comp contMDiff_subtype_val, fun x => ⟨((hv.2 t ht).2 x).1, ?_⟩⟩⟩
    have eq := laplacian_restrictOpen_of_contMDiffAt (g t) W
      (((hv.2 t ht).1 (x : M)).of_le (by simp))
    exact eq.symm ▸ ((hv.2 t ht).2 x).2
  obtain ⟨F, Y, u, w, _, hbal, hrep, hzero, hlift, hj, huB, hd⟩ := hu
  have hw : nativeHeatComparisonPath SW c T B w := by
    refine ⟨hrep.1, fun t ht => ⟨(hrep.2 t ht).1, fun x => ⟨?_, hd t ht x⟩⟩⟩
    have he : U t x = w t x := by rw [hlift t]; exact ((hj t ht).1 x).1
    rw [← he]
    exact huB t ht x
  have h := native_heat_cut_cost SW (isSolutionOn_restrictOpen S hS W) c T hT hr B K A
    w z η hk ha hη (fun x => hp x) hw hz
    (hc.comp (f := fun p : ℝ × W => (p.1, (p.2 : M)))
      ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn)
      (fun _ h => ⟨h.1, mem_univ _⟩))
    ⟨u, hbal.1, hzero, fun t ht => (hrep.2 t ht).2.1⟩
    (fun t ht => ⟨fun x => (hA t ht).1 x |>.trans_eq
      (metricScalarAt_restrictOpen (g t) W x).symm,
      (local_cost (g t) W χ hs).trans (hA t ht).2⟩) b hb
  refine le_trans (le_of_eq (congrArg (Real.exp (-K * b) * ·) ?_)) h
  have h0 (x : M) (hx : x ∉ (W : Set M)) : χ x * (U b x - v b x) ^ 2 = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hχ x) hx), zero_mul]
  unfold m
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    ← map_riemannianVolumeMeasure_restrictOpen (g b) W,
    W.isOpenEmbedding'.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he : U b x = w b x := by rw [hlift b]; exact ((hj b hb).1 x).1
  exact congrArg (fun r => η x * (r - z b x) ^ 2) he

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_killed_cut_cost))


end DifferentialGeometry.PDE.RicciFlow
end
