/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixGenerator

/-!
# The intrinsic initial generator and time-gap estimate

The identity-extended actual parametrix has the canonical right derivative
in the original Cm norm and a uniform first-order gap bound for C(m+2) input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The initial curve has the genuine one-sided original generator and
a uniform first-order time-gap bound in the intrinsic Cm function norm. -/
theorem intrinsicInitialCurve_generator_and_gap_bound
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ}
    (hO₀ : IsOpen O₀) (hO : IsOpen O) (hOO₀ : O ⊆ O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (O₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    {K : Set ℝ} (hK : IsCompact K) (hcK : Convex ℝ K) (hKO : K ⊆ O)
    (N m : ℕ) (hN : 1 ≤ N) :
    ∃ C > 0, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) f,
      let f₀ : IntrinsicScalarSpace q₀ m := (⟨f, hf.of_le (by simp)⟩ : C^m⟮I, M; ℝ⟯)
      ∀ s ∈ K, ∀ h₀ > 0, (∀ h ∈ Icc (0 : ℝ) h₀, s + h ∈ K) →
      ∃ hAs : ContMDiff I 𝓘(ℝ, ℝ) m (laplacianSubPotential (g s) (Q s) f),
        HasDerivWithinAt (intrinsicInitialCurve q₀ e b g Q hO d N m s f₀)
          (show IntrinsicScalarSpace q₀ m from (⟨_, hAs⟩ : C^m⟮I, M; ℝ⟯)) (Ici 0) 0 ∧
        ∀ h ∈ Icc (0 : ℝ) h₀,
          ‖intrinsicInitialCurve q₀ e b g Q hO d N m s f₀ h - f₀‖ ≤
            C * h * finiteCovariantNorm q₀ (m + 2) f hf := by
  let J := I.transContinuousLinearEquiv e
  let G := fun r => modelChangeMetric e (g r)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQJ := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  obtain ⟨C, hC, hb⟩ := d.initial_generator_and_gap_bound b G hO₀
    (modelChangeMetric_contMDiffOn e g O₀ hg) Q hQJ hO hOO₀ hK hcK hKO N m hN
  obtain ⟨A, hA, ha⟩ := exists_modelObservation_norm_bounds q₀ e m d.cores d.cover
  obtain ⟨B, hB, hbb⟩ := exists_intrinsicNorm_modelObservation_equivalence q₀ e d.cores d.cover
    (m + 2)
  refine ⟨A * C * B, mul_pos (mul_pos hA (zero_lt_one.trans_le hC)) hB, ?_⟩
  intro f hf f₀ s hs h₀ hh₀ hstay
  have hfJ := scalarContMDiff_modelChange e (m + 2) hf
  obtain ⟨hAsJ, hd, hn⟩ := hb f hfJ s hs h₀ hh₀ hstay
  have hAsI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr hAsJ
  have heA := laplacianSubPotential_modelChange e (g s) (Q s) (hf.of_le (by simp))
  have hAs := heA ▸ hAsI
  let Aₛ : IntrinsicScalarSpace q₀ m := (⟨_, hAs⟩ : C^m⟮I, M; ℝ⟯)
  let L := modelObservationCLM q₀ e m d.cores d.cover
  have hecurve : (fun h => L (intrinsicInitialCurve q₀ e b g Q hO d N m s f₀ h)) =
      d.initialChartJetCurve b G Q hO N m s f (hfJ.of_le (by simp)) :=
    funext (modelObservation_intrinsicInitialCurve q₀ e b g Q hO d N m s f₀)
  have heobs : L Aₛ = finiteChartJetObservation d.cores m _ hAsJ := by
    change modelObservationCLM q₀ e m d.cores d.cover Aₛ = _
    rw [modelObservationCLM_apply]
    exact finiteChartJetObservation_congr d.cores m _ hAsJ heA.symm
  refine ⟨hAs, ?_, ?_⟩
  · apply (hasDerivWithinAt_modelObservation_iff q₀ e m d.cores d.cover _ Aₛ
      (show (0 : ℝ) ∈ Ici 0 from by simp)).mpr
    change HasDerivWithinAt (fun h => L (intrinsicInitialCurve q₀ e b g Q hO d N m s f₀ h))
      (L Aₛ) (Ici 0) 0
    rw [hecurve, heobs]
    exact hd
  · intro h hh
    have hnorm := (ha (intrinsicInitialCurve q₀ e b g Q hO d N m s f₀ h - f₀)).1
    have he : L (intrinsicInitialCurve q₀ e b g Q hO d N m s f₀ h - f₀) =
        d.initialChartJetCurve b G Q hO N m s f (hfJ.of_le (by simp)) h -
        finiteChartJetObservation d.cores m f (hfJ.of_le (by simp)) := by
      rw [map_sub, congrFun hecurve h]
      rfl
    have hnorm' := hnorm.trans_eq (congrArg (fun u : FiniteChartJetSpace d.cores m => A * ‖u‖) he)
    calc
      _ ≤ A * ‖d.initialChartJetCurve b G Q hO N m s f (hfJ.of_le (by simp)) h -
          finiteChartJetObservation d.cores m f (hfJ.of_le (by simp))‖ := hnorm'
      _ ≤ A * (C * h * ‖finiteChartJetObservation d.cores (m + 2) f hfJ‖) :=
        mul_le_mul_of_nonneg_left (hn h hh) hA.le
      _ ≤ A * (C * h * (B * finiteCovariantNorm q₀ (m + 2) f hf)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hbb f hf hfJ).2
            (mul_nonneg (zero_le_one.trans hC) hh.1)) hA.le
      _ = _ := by ring

/-- The one-sided initial derivative of the actual mass action is the
original negative potential, in every fixed intrinsic finite norm. -/
theorem intrinsicInitialCurve_mass_generator
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ}
    (hO₀ : IsOpen O₀) (hO : IsOpen O) (hOO₀ : O ⊆ O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (O₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    {K : Set ℝ} (hK : IsCompact K) (hcK : Convex ℝ K) (hKO : K ⊆ O)
    (N m : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ K) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hstay : ∀ h ∈ Icc (0 : ℝ) h₀, s + h ∈ K) :
    ∃ hQs : ContMDiff I 𝓘(ℝ, ℝ) m (Q s),
      HasDerivWithinAt (intrinsicInitialCurve q₀ e b g Q hO d N m s
        (show IntrinsicScalarSpace q₀ m from (⟨fun _ => 1, contMDiff_const⟩ : C^m⟮I, M; ℝ⟯)))
        (show IntrinsicScalarSpace q₀ m from
          (⟨fun x => -Q s x, hQs.neg⟩ : C^m⟮I, M; ℝ⟯)) (Ici 0) 0 := by
  have hQs : ContMDiff I 𝓘(ℝ, ℝ) m (Q s) := by
    rw [← contMDiffOn_univ]
    exact (hQ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ⟨hOO₀ (hKO hs), mem_univ _⟩)).of_le (by simp)
  obtain ⟨_, _, hb⟩ := intrinsicInitialCurve_generator_and_gap_bound q₀ e b g hO₀ hO hOO₀
    hg Q hQ d hK hcK hKO N m hN
  obtain ⟨hAs, hd, _⟩ := hb (fun _ => 1) contMDiff_const s hs h₀ hh₀ hstay
  refine ⟨hQs, hd.congr_deriv ?_⟩
  apply DFunLike.ext
  intro x
  change laplacianSubPotential (g s) (Q s) (fun _ => 1) x = -Q s x
  rw [laplacianSubPotential_const]
  exact mul_one _

end HeatParametrix
