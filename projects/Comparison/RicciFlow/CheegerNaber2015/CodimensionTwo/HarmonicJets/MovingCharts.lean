import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicJets.Invariant
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicJets.Model
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicRecovery.Alignment

/-! In moving harmonic charts, true harmonic coordinates converging to the marked Euclidean
comparison have asymptotically Euclidean Gram matrix and vanishing invariant Hessians. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))] {r : ℝ} {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i)}

theorem exists_flat_jets_on_moving_charts (hr : r ≤ 1)
    (h : ∀ i, IsEllipticChart (g i) (1 / 2) 2 (o i) r (φ i))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hRic : ∀ i (z : coordinateBall n r),
      Real.sqrt (normSq0S (g i) (φ i z) 2 (metricRicciAt (g i) (φ i z))) ≤ η i)
    (u : ∀ i, Fin n → M i → ℝ) (hs : ∀ i j, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (u i j) (φ i '' ball 0 r))
    (hh : ∀ i j, ∀ x ∈ φ i '' ball 0 r, laplacian (LeviCivita (g i)) (g i) (u i j) x = 0)
    {V A : ℝ} (hv : ∀ i j, ∀ x ∈ ball 0 r, |u i j (φ i x)| ≤ V)
    (hgrad : ∀ i j, ∀ x ∈ ball 0 r, Real.sqrt (normGradSqFun (g i) (u i j) (φ i x)) ≤ A)
    (F : ∀ i, M i → Euc n) {B : ℝ} (hb : ∀ i x, ‖F i x‖ ≤ B)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ i, ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r,
      |dist (F i (φ i x)) (F i (φ i y)) -
        (riemannianEDistOf (g i) (φ i x) (φ i y)).toReal| ≤ δ i)
    (hal : ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ x ∈ ball 0 r,
      dist (u i j (φ i x)) (F i (φ i x) j) < ε) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      (∀ j k, Tendsto (fun i => (g (ρ i)).inner (o (ρ i)) (gradFun (g (ρ i)) (u (ρ i) j) (o (ρ i)))
        (gradFun (g (ρ i)) (u (ρ i) k) (o (ρ i)))) atTop (𝓝 (if j = k then 1 else 0))) ∧
      ∀ j, Tendsto (fun i => normSq0S (g (ρ i)) (o (ρ i)) 2
        (hessTensorAt (g (ρ i)) (u (ρ i) j) (o (ρ i)))) atTop (𝓝 0) := by
  let a := r / 100
  let s := r / 2
  have hp := (h 0).chart.radius_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have has : a < s := by dsimp [a,s]; linarith
  have hsr : s < r := half_lt_self hp
  let f (i : ℕ) (x : closedBall (0 : Euc n) a) := F i (φ i x)
  obtain ⟨σ,G,H,_⟩ := exists_weaklyRicciFlat_holder_chartLimit hr h hη hRic
  obtain ⟨τ,Ψ,hτ,hLip,hconv,hdist⟩ := H.toIsSobolevChartLimit.exists_uniform_parameter_comparison
    ha has hsr (by dsimp [a,s]; linarith) 0 f (fun i z => by simpa [f] using hb i (φ i z))
    hδ (fun i x y => hd i x (closedBall_subset_ball (has.trans hsr) x.property)
      y (closedBall_subset_ball (has.trans hsr) y.property))
  obtain ⟨e,he,heΨ,hes,hD⟩ := exists_smooth_euclidean_parameter_isometry ha has hsr
    (h 0).ellipticity.lower_pos G H.symmetric (fun z v => (H.elliptic z v).1)
    (H.smooth_covariant (hη.comp H.strictMono.tendsto_atTop) (fun i => hRic (σ i)))
    Ψ hLip.continuous hdist
  let ρ := σ ∘ τ
  have hρ : StrictMono ρ := H.strictMono.comp hτ
  have hsm : ContDiffOn ℝ ∞ e (ball 0 a) := he ▸ hes
  have hpos z v (hn : v ≠ 0) : 0 < G z v v :=
    (mul_pos (by norm_num : 0 < (1 / 2 : ℝ)^2) (sq_pos_of_pos (norm_pos_iff.mpr hn))).trans_le
      (H.elliptic z v).1
  have hj : (∀ i j : Fin n, parameterGradientPair (limitInverseEntry G)
      (fun y => e y i) (fun y => e y j) 0 = (if i = j then 1 else 0)) ∧
      ∀ j i k, parameterHessian (limitConnection G) (fun y => e y j) i k 0 = 0 :=
    flat_model_jets (has.trans hsr).le e hsm hD hpos (mem_ball_self ha)
  have hu (j : Fin n) : TendstoUniformlyOn (fun i => u (ρ i) j ∘ φ (ρ i)) (fun x => e x j)
      atTop (ball 0 a) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hconv (ε/2) (half_pos hε),
      hρ.tendsto_atTop.eventually (hal j (ε/2) (half_pos hε))] with i hi hi'
    intro x hx
    let z : closedBall (0 : Euc n) a := ⟨x,ball_subset_closedBall hx⟩
    have hΨ : e x = Ψ z := heΨ z hx
    have H₁ := PiLp.dist_apply_le (Ψ z) (f (ρ i) z) j
    have H₂ := hi' x (ball_subset_ball (has.trans hsr).le hx)
    change dist (e x j) (u (ρ i) j (φ (ρ i) x)) < ε
    rw [hΨ]
    apply (dist_triangle _ (f (ρ i) z j) _).trans_lt
    rw [dist_comm] at H₂
    exact lt_of_lt_of_le (add_lt_add (H₁.trans_lt (hi z)) H₂) (by linarith)
  have jets (j : Fin n) : Tendsto (fun i => fderiv ℝ (u (ρ i) j ∘ φ (ρ i)) 0) atTop
      (𝓝 (fderiv ℝ (fun y => e y j) 0)) ∧ Tendsto (fun i => fderiv ℝ
        (fderiv ℝ (u (ρ i) j ∘ φ (ρ i))) 0) atTop (𝓝 (fderiv ℝ (fderiv ℝ (fun y => e y j)) 0)) :=
    tendsto_two_jets_of_harmonic (fun i => h (ρ i)) (fun i => u (ρ i) j)
    (fun i => hs (ρ i) j) (fun i => hh (ρ i) j) (fun i => hv (ρ i) j)
    (fun i => hgrad (ρ i) j) ha (hu j)
  have hh₀ : (0 : Euc n) ∈ ball 0 r := mem_ball_self hp
  have ht : Tendsto (fun i => (τ i, (0 : Euc n))) atTop (atTop ×ˢ 𝓝 0) :=
    hτ.tendsto_atTop.prodMk tendsto_const_nhds
  have hfs (j : Fin n) : ContDiffAt ℝ 2 (fun x => e x j) 0 := by
    let P := (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ)
    exact (P.contDiff.contDiffAt.comp 0
      (hsm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self ha)))).of_le (by simp)
  have hIA (i j : ModelIndex n) : Tendsto (fun l => (h (ρ l)).chart.principal i j 0)
      atTop (𝓝 (limitInverseEntry G i j 0)) := by
    have E := (H.joint_inverse (x := (0 : Euc n)) hh₀ i j).comp ht
    change Tendsto (fun l => parameterScalar ((h (σ (τ l))).chart.inverseEntry i j) (0 : Euc n))
      atTop (𝓝 (limitInverseEntry G i j 0))
    exact E
  have hCA (i j k : ModelIndex n) : Tendsto (fun l => (h (ρ l)).chart.parameterConnection i j k 0)
      atTop (𝓝 (limitConnection G i j k 0)) := by
    have E := (H.joint_connection (x := (0 : Euc n)) hh₀ i j k).comp ht
    change Tendsto (fun l => (h (σ (τ l))).chart.parameterConnection i j k 0)
      atTop (𝓝 (limitConnection G i j k 0))
    exact E
  obtain ⟨hg,hh'⟩ := tendsto_invariant_jets_at_origin (M := fun i => M (ρ i))
    (g := fun i => g (ρ i)) (o := fun i => o (ρ i)) (φ := fun i => φ (ρ i))
    (fun i => h (ρ i)) (fun i => u (ρ i)) (fun i => hs (ρ i)) (fun j x => e x j) hfs
    (fun j => (jets j).1) (fun j => (jets j).2) (limitInverseEntry G) (limitConnection G)
    hIA hCA hj.2
  refine ⟨ρ,hρ,fun i j => ?_,hh'⟩
  simpa only [hj.1 i j] using hg i j

end DifferentialGeometry.HarmonicRadius
