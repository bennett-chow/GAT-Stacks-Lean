/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GlobalCoefficientProduction
import RicciFlow.Analysis.Heat.Evolving.NormalResidual

/-!
# An actual cutoff parametrix produced from a smooth metric family

One common normal graph and one coherent coefficient sequence are constructed
before all truncation orders. The cutoff is the explicit squared-distance
cutoff; its zero collar, joint smoothness and global residual law are proved.
The potential, coefficients and time derivatives retain their actual geometric
meaning. Uniform residual estimates and the corrected heat kernel are not
asserted here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
open DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

/-- A complete smooth metric family and a smooth scalar potential produce one
actual normal cutoff parametrix family, with joint regularity and the exact
global heat residual for every finite truncation. No graph, frame, coefficient,
transport law, cutoff or residual identity is supplied as a hypothesis. The
constructed normal graph, its radial laws, the smooth phase and the actual
eikonal identity are retained for downstream integral and residual consumers. -/
theorem exists_normal_parametrix_family
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ univ) :
    ∃ V : Set (ℝ × M), IsOpen V ∧ C ⊆ V ∧ V ⊆ J ×ˢ univ ∧
      ∃ r ρ : ℝ, 0 < ρ ∧ 2 * ρ < r ∧ ∃ ψ : ℕ → ℝ × (M × M) → ℝ,
        let D := {q : ℝ × (M × M) | (q.1, q.2.1) ∈ V ∧
          q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r}
        (∃ Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
          (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞,
          Φ.source = {z | (z.1, z.2.proj) ∈ V ∧ z.2.snd ∈ gBall (g z.1) z.2.proj r} ∧
          Φ.target = D ∧
          Φ.toFun = (fun z : ℝ × TangentBundle I M =>
            (z.1, z.2.proj, expMap (g z.1) z.2.proj z.2.snd)) ∧
          (∀ z ∈ Φ.source, riemannianEDistOf (g z.1) z.2.proj
            (expMap (g z.1) z.2.proj z.2.snd) =
              ENNReal.ofReal (Real.sqrt ((g z.1).inner z.2.proj z.2.snd z.2.snd))) ∧
          ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
            (fun z : ℝ × (M × M) =>
              (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2) D ∧
          (∀ z ∈ D, (g z.1).inner z.2.2
            (gradientFun (g z.1) (fun x => (riemannianEDistOf (g z.1) z.2.1 x).toReal ^ 2) z.2.2)
            (gradientFun (g z.1) (fun x => (riemannianEDistOf (g z.1) z.2.1 x).toReal ^ 2) z.2.2) =
              4 * (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2)) ∧
        (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D) ∧
        (∀ q ∈ D, 0 < ψ 0 q) ∧
        (∀ p ∈ V, ψ 0 (p.1, p.2, p.2) = 1) ∧
        (∀ q ∈ D, coefficientTransportOperator g 0 (ψ 0) q = 0) ∧
        (∀ j q, q ∈ D → coefficientTransportOperator g (j + 1) (ψ (j + 1)) q =
          -coefficientHeatOperator g Q (ψ j) q) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (normalCutoff g D ρ)
          {q | (q.1, q.2.1) ∈ V} ∧
        (∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
          normalCutoff g D ρ =ᶠ[𝓝 q] 0) ∧
        (∀ N : ℕ, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
          (fun z : ℝ × (ℝ × (M × M)) => normalParametrix g ψ D ρ N z.1 z.2)
          {z | z.1 < z.2.1 ∧ (z.2.1, z.2.2.1) ∈ V}) ∧
        (∀ (N : ℕ) (s : ℝ) (q : ℝ × (M × M)), s < q.1 → q ∈ D →
          coefficientHeatOperator g Q (normalGaussianSum g ψ N s) q =
            gaussianPhase (Module.finrank ℝ E) (q.1 - s)
              ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) *
              (q.1 - s) ^ N * coefficientHeatOperator g Q (ψ N) q) ∧
        (∀ (N : ℕ) (s : ℝ) (q : ℝ × (M × M)), s < q.1 → (q.1, q.2.1) ∈ V →
          coefficientHeatOperator g Q (normalParametrix g ψ D ρ N s) q =
            normalCutoff g D ρ q *
              (gaussianPhase (Module.finrank ℝ E) (q.1 - s)
                ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) *
                (q.1 - s) ^ N * coefficientHeatOperator g Q (ψ N) q) +
              coefficientHeatCommutator g (normalCutoff g D ρ) (normalGaussianSum g ψ N s) q) := by
  obtain ⟨V, hV, hCV, hVJ, r, hr, Φ, hsrc, htgt, _, _, hd, hS, hF⟩ :=
    exists_expMap_uniform_normal_neighborhood g hJ hcomplete hg hC hCJ
      isOpen_univ (fun _ _ => mem_univ _)
  obtain ⟨ψ, hψ, hpos, hdiag, heq0, heq⟩ := exists_global_coefficients_of_normal_graph
    b g hJ hg hcomplete Q hQ hV hVJ hr Φ hsrc htgt hF hd hS
  let ρ := r / 4
  have hρ : 0 < ρ := div_pos hr (by norm_num)
  have hρr : 2 * ρ < r := by dsimp only [ρ]; linarith
  have hgV := hg.mono hVJ
  have hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ Φ.target →
      normalCutoff g Φ.target ρ =ᶠ[𝓝 q] 0 := by
    intro q hqV hq
    exact normalCutoff_eventually_zero_of_notMem_target b g hV hgV hρ hρr
      Φ hsrc htgt hF hd hq hqV
  have heik : ∀ q ∈ Φ.target, (g q.1).inner q.2.2
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2)
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2) =
        4 * (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 := by
    intro q hq
    have hb : (q.1, q.2.1) ∈ V := by rw [htgt] at hq; exact hq.1
    have hz : (q.1, (⟨q.2.1, (0 : E)⟩ : TangentBundle I M)) ∈ Φ.source := by
      rw [hsrc]
      refine ⟨hb, ?_⟩
      change Real.sqrt ((g q.1).inner q.2.1 0 0) < r
      simpa only [map_zero, Real.sqrt_zero] using hr
    exact (distance_sq_gradient_hessian_of_expMap_parameter_graph g q.1 q.2.1
      (hcomplete q.1 (hVJ hb).1) Φ hF hd hz).1 q.2.2 hq
  refine ⟨V, hV, hCV, hVJ, r, ρ, hρ, hρr, ψ, ?_⟩
  dsimp only
  rw [← htgt]
  refine ⟨⟨Φ, hsrc, rfl, hF, hd, hS, heik⟩, ?_⟩
  refine ⟨hψ, hpos, ?_, heq0, heq, ?_, hzero, ?_, ?_, ?_⟩
  · intro p hp
    apply hdiag p
    rw [htgt]
    refine ⟨hp, ?_⟩
    change riemannianEDistOf (g p.1) p.2 p.2 < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  · exact contMDiffOn_normalCutoff b g hV hgV hρ hρr Φ hsrc htgt hF hd hS
  · intro N
    exact contMDiffOn_normalParametrix g ψ Φ.open_target V ρ N hS (fun j _ => hψ j) hzero
  · intro N s q hs hq
    exact normalGaussianSum_residual_of_transport g Q ψ N hs
      (hS.contMDiffAt (Φ.open_target.mem_nhds hq))
      (fun j _ => (hψ j).contMDiffAt (Φ.open_target.mem_nhds hq))
      (heik q hq) (heq0 q hq) (fun j _ => heq j q hq)
  · intro N s q hs hqV
    exact normalParametrix_residual_of_transport g Q ψ Φ.open_target V ρ N hS
      (fun j _ => hψ j) heik heq0 (fun j _ => heq j) hzero hs hqV

end HeatParametrix
