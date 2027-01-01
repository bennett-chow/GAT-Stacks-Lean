import RicciFlow.VolumeDichotomy.SignedEigenConnectionTrace
import RicciFlow.VolumeDichotomy.SignedTopScalarTrace
import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionGerm

/-! # Intrinsic cancellation of the principal connection correction

The differentiated correction uses the actual projected connection; metric
compatibility cancels its principal diagonal without any eigenvalue gap.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Local metric compatibility cancels the derivative of the matrix connection
correction at a synchronous principal point, in every ambient direction. -/
theorem synchronous_connection_correction_mvfderiv
    {n : Type*} [Fintype n] [DecidableEq n]
    (A Γ : M → Matrix n n ℝ) (x : M) (V : TangentSpace I x) (μ : n → ℝ)
    (hA : ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => A y i j) x)
    (hΓ : ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Γ y i j) x)
    (hskew : ∀ᶠ y in nhds x, ∀ i j, Γ y i j = -Γ y j i)
    (hsync : Γ x = 0) (hdiag : A x = Matrix.diagonal μ) (k : n) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => ((Γ y).transpose * A y + A y * Γ y) k k) x ∧
    mvfderiv I (fun y => ((Γ y).transpose * A y + A y * Γ y) k k) x V = 0 := by
  classical
  let F : M → ℝ := fun y => ∑ r, Γ y r k * A y r k
  let G : M → ℝ := fun y => ∑ r, A y k r * Γ y r k
  have hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x := by
    have hh := mdifferentiableAt_finset_sum Finset.univ
      (fun r y => Γ y r k * A y r k) (fun r _ => (hΓ r k).mul (hA r k))
    have he : (∑ r, fun y => Γ y r k * A y r k) = F := by
      funext y
      simp only [F, Finset.sum_apply]
    rw [he] at hh
    exact hh
  have hG : MDifferentiableAt I 𝓘(ℝ, ℝ) G x := by
    have hh := mdifferentiableAt_finset_sum Finset.univ
      (fun r y => A y k r * Γ y r k) (fun r _ => (hA k r).mul (hΓ r k))
    have he : (∑ r, fun y => A y k r * Γ y r k) = G := by
      funext y
      simp only [G, Finset.sum_apply]
    rw [he] at hh
    exact hh
  have he : (fun y => ((Γ y).transpose * A y + A y * Γ y) k k) =
      fun y => F y + G y := by
    funext y
    simp only [F, G, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [he]
  refine ⟨hF.add hG, ?_⟩
  have hz : (fun y => Γ y k k) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [hskew] with y hy
    linarith [hy k k]
  have hd : mvfderiv I (fun y => Γ y k k) x V = 0 := by
    rw [DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr V hz, mvfderiv_const]
    rfl
  have dF := mvfderiv_finset_sum_mul_at Finset.univ
    (fun r y => Γ y r k) (fun r y => A y r k) V
    (fun r _ => hΓ r k) (fun r _ => hA r k)
  have dG := mvfderiv_finset_sum_mul_at Finset.univ
    (fun r y => A y k r) (fun r y => Γ y r k) V
    (fun r _ => hA k r) (fun r _ => hΓ r k)
  have hadd := congrArg (fun L => L V) (_root_.mvfderiv_add hF hG)
  change mvfderiv I (fun y => F y + G y) x V =
    mvfderiv I F x V + mvfderiv I G x V at hadd
  rw [hadd]
  dsimp only [F, G]
  rw [dF, dG]
  simp [hsync, hdiag, Matrix.diagonal_apply, hd, ite_mul]

/-- The intrinsic derivative of the genuine four curvature-slot correction
vanishes on each principal diagonal in the constructed synchronous frame.
The smoothness assertion permits the scalar second-derivative product rule. -/
theorem horizontalHodge_connection_slots_mvfderiv [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (X : SmoothTangentField (I := I) (M := M)) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (hdim : Module.finrank ℝ E = 4) (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (k : Fin 3) (V : TangentSpace I x) :
    let slots : Fin 4 → Fin 3 := ![(horizontalHodgePair k).1, (horizontalHodgePair k).2,
      (horizontalHodgePair k).2, (horizontalHodgePair k).1]
    let C := fun y => ∑ q, metricRm04 g y
      (Function.update (fun j => G.horizontal (slots j) y) q
        (normalComplementCov g (fun z => G.normal z)
          (fun z => G.horizontal (slots q) z) y (X y)))
    MDifferentiableAt I 𝓘(ℝ, ℝ) C x ∧ mvfderiv I C x V = 0 := by
  classical
  intro slots C
  let A := horizontalHodgeSectionalMatrix g G.horizontal
  let Γ := fun y => horizontalInducedConnectionMatrix g (fun z => G.normal z)
    G.horizontal y (X y)
  have hA i j : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => A y i j) x := by
    have hh := tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![G.horizontal (horizontalHodgePair i).1, G.horizontal (horizontalHodgePair i).2,
        G.horizontal (horizontalHodgePair j).2, G.horizontal (horizontalHodgePair j).1] x
    exact hh.mdifferentiableAt (by simp)
  have hΓ i j : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Γ y i j) x := by
    let D := eigenConnectionProjectedDerivativeField g G.normal X (G.horizontal j)
    have hh := DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g D (G.horizontal i)
    have hD y : D y = normalComplementCov g (fun z => G.normal z)
        (fun z => G.horizontal j z) y (X y) := rfl
    have he : (fun y => g.inner y (D y) (G.horizontal i y)) =
        (fun y => horizontalInducedConnectionMatrix g (fun z => G.normal z)
          G.horizontal y (X y) i j) := by
      funext y
      rw [hD]
      rfl
    rw [he] at hh
    exact hh.mdifferentiableAt (by simp)
  have hnear : ∀ᶠ y in nhds x,
      HorizontalOrthonormalFrameAt g G.normal G.horizontal y ∧
      ∀ᶠ z in nhds y, HorizontalOrthonormalFrameAt g G.normal G.horizontal z :=
    G.orthonormal_germ.and G.orthonormal_germ.eventually_nhds
  have hskew : ∀ᶠ y in nhds x, ∀ i j, Γ y i j = -Γ y j i := by
    filter_upwards [hnear] with y hy
    exact horizontalInducedConnectionMatrix_skew g (fun z => G.normal z)
      G.horizontal y (X y) hy.1.2.1
      (fun i j => hy.2.mono fun z hz => hz.2.2 i j)
  have hsync : Γ x = 0 :=
    potentialSynchronous_inducedConnectionMatrix_zero g f x b G (X x)
  have hh := synchronous_connection_correction_mvfderiv A Γ x V μ hA hΓ hskew hsync hdiag k
  have he : C =ᶠ[nhds x] fun y => ((Γ y).transpose * A y + A y * Γ y) k k := by
    filter_upwards [hnear] with y hy
    have hgeom := mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g y)
    have hstd (i j k l : Fin 3) :
        tensor04StandardAt (metricRm04At g y) (G.horizontal i y)
          (G.horizontal j y) (G.horizontal k y) (G.horizontal l y) =
        metricRm04 g y ![G.horizontal i y, G.horizontal j y,
          G.horizontal k y, G.horizontal l y] := by
      rw [metricRm04_apply]
      rfl
    have hF i j k l := hgeom.anti_first (G.horizontal i y)
      (G.horizontal j y) (G.horizontal k y) (G.horizontal l y)
    have hL i j k l := hgeom.anti_last (G.horizontal i y)
      (G.horizontal j y) (G.horizontal k y) (G.horizontal l y)
    simp only [hstd] at hF hL
    exact horizontalHodge_actual_connection_slots g G.normal G.horizontal y hdim hy.1
      (fun i j => hy.2.mono fun z hz => hz.2.2 i j) (metricRm04 g) hF hL (X y) k k
  exact ⟨hh.1.congr_of_eventuallyEq he,
    (DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr V he).trans hh.2⟩

/-- At a principal synchronous frame, every diagonal entry of the genuine
induced curvature drift Laplacian is the scalar drift Laplacian of that
moving matrix entry. No eigenvalue simplicity or gap assumption is used. -/
theorem horizontalHodge_induced_drift_eq_scalar_drift [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (k : Fin 3) :
    inducedTensorDriftLaplacian g f (fun y => G.normal y) (metricRm04 g)
      (signedDifferentiationFrame g hdim x)
      ![G.horizontal (horizontalHodgePair k).1, G.horizontal (horizontalHodgePair k).2,
        G.horizontal (horizontalHodgePair k).2, G.horizontal (horizontalHodgePair k).1] x =
      laplacian (LeviCivita g) g
        (fun y => horizontalHodgeSectionalMatrix g G.horizontal y k k) x -
      mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y k k)
        x (gradFun g f x) := by
  classical
  let slots : Fin 4 → Fin 3 := ![(horizontalHodgePair k).1, (horizontalHodgePair k).2,
    (horizontalHodgePair k).2, (horizontalHodgePair k).1]
  let U := fun q => G.horizontal (slots q)
  let e := signedDifferentiationFrame g hdim x
  let s : M → ℝ := fun y => metricRm04 g y (fun q => U q y)
  let C := fun a y => ∑ q, metricRm04 g y
    (Function.update (fun j => U j y) q
      (normalComplementCov g (fun z => G.normal z) (fun z => U q z) y (e a y)))
  have hUfields : U =
      ![G.horizontal (horizontalHodgePair k).1, G.horizontal (horizontalHodgePair k).2,
        G.horizontal (horizontalHodgePair k).2, G.horizontal (horizontalHodgePair k).1] := by
    ext q
    fin_cases q <;> rfl
  have hsfun : (fun y => horizontalHodgeSectionalMatrix g G.horizontal y k k) = s := by
    funext y
    unfold horizontalHodgeSectionalMatrix
    change _ = metricRm04 g y (fun q => U q y)
    congr 1
    ext q
    fin_cases q <;> rfl
  rw [hsfun, ← hUfields]
  have hU q : (fun y => g.inner y (U q y) (G.normal y)) =ᶠ[nhds x] fun _ => 0 := by
    exact G.orthonormal_germ.mono fun y hy => hy.2.1 (slots q)
  have hsync V q : metricCov g (fun y => U q y) x V =
      (-g.inner x (U q x) (metricCov g (fun y => G.normal y) x V)) • G.normal x :=
    G.synchronous V (slots q)
  have ht := inducedTensorDriftLaplacian_scalar_trace_synchronous g f G.normal
    (metricRm04 g) e U x G.orthonormal_germ.self_of_nhds.1 hU hsync
  change inducedTensorDriftLaplacian g f (fun y => G.normal y) (metricRm04 g) e U x =
    (∑ a, (mvfderiv I (fun y => mvfderiv I s y (e a y) - C a y) x (e a x) -
      mvfderiv I s x (metricCov g (fun y => e a y) x (e a x)))) -
      mvfderiv I s x (gradFun g f x) at ht
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ s :=
    TensorMultilinear.contMDiff_tensor0SField_apply (metricRm04 g) U
  have hC a : MDifferentiableAt I 𝓘(ℝ, ℝ) (C a) x ∧
      mvfderiv I (C a) x (e a x) = 0 :=
    horizontalHodge_connection_slots_mvfderiv g f (e a) x b G hdim μ hdiag k (e a x)
  have hθ : MDiffAtCotangent (mvfderiv I s) x :=
    ((cotangentCov_mvfderiv_smooth (I := I) hs) x).mdifferentiableAt (by simp)
  have hterm a :
      mvfderiv I (fun y => mvfderiv I s y (e a y) - C a y) x (e a x) -
        mvfderiv I s x (metricCov g (fun y => e a y) x (e a x)) =
      abstractHessian g s x (e a x) (e a x) := by
    have hd := mvfderiv_apply_contMDiff I s hs (e a)
    have hh := congrArg (fun L => L (e a x))
      (_root_.mvfderiv_sub (hd.mdifferentiableAt (by simp)) (hC a).1)
    change mvfderiv I (fun y => mvfderiv I s y (e a y) - C a y) x (e a x) =
      mvfderiv I (fun y => mvfderiv I s y (e a y)) x (e a x) -
        mvfderiv I (C a) x (e a x) at hh
    rw [(hC a).2, sub_zero] at hh
    rw [hh]
    have hp := cotangentCov_dualPairing (LeviCivita g) hθ
      ((e a).contMDiff.mdifferentiableAt (by simp)) (e a x)
    change mvfderiv I (fun y => mvfderiv I s y (e a y)) x (e a x) =
      abstractHessian g s x (e a x) (e a x) +
        mvfderiv I s x (metricCov g (fun y => e a y) x (e a x)) at hp
    linarith only [hp]
  have hlap := laplacian_eq_signed_frame_trace_of_germ g hdim x
    isOpen_univ (Set.mem_univ x) hs.contMDiffOn
  rw [ht]
  simp_rw [hterm]
  rw [← hlap]

/-- The same diagonal identity for the canonical potential-normal operator
used in the projected curvature evolution estimates. -/
theorem horizontalHodge_potentialNormal_induced_drift_eq_scalar_drift [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (k : Fin 3) :
    inducedTensorDriftLaplacian g f (potentialUnitNormal g f) (metricRm04 g)
      (signedDifferentiationFrame g hdim x)
      ![G.horizontal (horizontalHodgePair k).1, G.horizontal (horizontalHodgePair k).2,
        G.horizontal (horizontalHodgePair k).2, G.horizontal (horizontalHodgePair k).1] x =
      laplacian (LeviCivita g) g
        (fun y => horizontalHodgeSectionalMatrix g G.horizontal y k k) x -
      mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y k k)
        x (gradFun g f x) := by
  rw [← inducedTensorDriftLaplacian_eq_smooth_normal_germ g f x G.normal
    (potentialUnitNormal g f) G.normal_germ (metricRm04 g)
    (signedDifferentiationFrame g hdim x)
    ![G.horizontal (horizontalHodgePair k).1, G.horizontal (horizontalHodgePair k).2,
      G.horizontal (horizontalHodgePair k).2, G.horizontal (horizontalHodgePair k).1]]
  exact horizontalHodge_induced_drift_eq_scalar_drift g f hdim x b G μ hdiag k

end RicciFlow.VolumeDichotomy
