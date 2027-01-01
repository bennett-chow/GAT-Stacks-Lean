import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularTransport.ObservedMap
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularTransport.Scaling

/-! Align a marked collar from the actual first-jet bounds in overlapping original body charts. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The same transfer used to classify the body can be postcomposed with one ambient
diffeomorphism to preserve the original angular and radial coordinates on the middle collar. -/
theorem exists_body_chart_angular_alignment {n : ℕ} {Q : RoundSphereQuotient V 3}
    {W : Q.Q → Euc n} (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W) (hi : Injective W)
    (hd : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 n) W q)) {l a b c d r A₀ : ℝ}
    (hl : 11 / 8 ≤ l) (hla : l < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hdr : d < r) (hr : r ≤ 13 / 8) (hA₀ : 0 < A₀) :
    ∃ θ > 0, ∀ (M N : Type*) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [TopologicalSpace N] [ChartedSpace V N] [T2Space N]
      (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (A : ℝ) (hA : 0 < A)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (f : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) N ∞) (T : M → N)
      (ε : ℝ), A₀ ≤ A → IsMarkedC1RoundShellApproximation Q
        (scaleMetric (A ^ 2) (sq_pos_of_pos hA) g) p (1 / 2) 2 ε e → ε ≤ 1 / 64 →
      roundShell Q 1 (15 / 8) ⊆ f.source →
      let U := openCartesianAnnulus l r
      let X := e ∘ roundShellCover Q
      let E (j : Option (Option (Fin n))) (x : M) :=
        shellObservation f (angularBodyTest W j) (T x) - shellObservation e (angularBodyTest W j) x
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (T ∘ X) U →
      (∀ z ∈ U, ∃ (o : M) (R : ℝ) (φ : OpenPartialHomeomorph V M) (x : V),
        0 < R ∧ IsChart g o R φ ∧ x ∈ ball 0 R ∧ φ x = X z ∧
        ∀ j, |E j (φ x)| < θ ∧ ‖fderiv ℝ (E j ∘ φ) x‖ < θ) →
      ∃ D : N ≃ₘ⟮𝓡 4,𝓡 4⟯ N, (∀ q ∈ roundShell Q b c, D (T (e q)) = f q) ∧
        ∀ y ∉ f '' roundShell Q a d, D y = y := by
  obtain ⟨γ,hγ,hcor⟩ := exists_ambient_angular_alignment hW hi hd hl hla hab hbc hcd hdr hr
  let θ := min γ (A₀*γ/4)
  have hθ : 0 < θ := lt_min hγ (by positivity)
  refine ⟨θ,hθ,?_⟩
  intro M N _ _ _ _ _ _ _ g p A hA e f T ε hscale H hε hsource U X E hsm hchart
  have hse : roundShell Q 1 (15/8) ⊆ e.source := fun _ h => H.source
    ⟨(by norm_num : (1/2:ℝ) ≤ 1).trans h.1,h.2.trans (by norm_num)⟩
  have hsf : roundShell Q a d ⊆ f.source := fun _ h =>
    hsource ⟨by linarith [h.1],by linarith [h.2]⟩
  apply hcor N f (T ∘ e) hsf hsm
  intro j z hz
  obtain ⟨o,R,φ,x,hR,hφ,hx,hp,hB⟩ := hchart z hz
  have hu {z : V} (hz : z ∈ U) : z ∈ openCartesianAnnulus (1/2) 2 :=
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hπ {z : V} (hz : z ∈ U) : roundShellCover Q z ∈ e.source := by
    apply hse
    change (roundShellCover Q z).1.val ∈ Icc 1 (15/8:ℝ)
    rw [roundShellCover_radius Q z (norm_pos_iff.mp (by linarith [(hu hz).1]))]
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  let v := angularBodyTest W j
  let hfun (z : V) := shellObservation f v (T (X z))-v (roundShellCover Q z)
  have he {y} (hy : y ∈ U) : E j (X y) = hfun y := by
    change shellObservation f v (T (X y)) - shellObservation e v (e (roundShellCover Q y)) = _
    rw [shellObservation_model _ _ (hπ hy)]
  have hhe : E j ∘ X =ᶠ[𝓝 z] hfun := by
    filter_upwards [U.isOpen.mem_nhds hz] with y hy using he hy
  have hv := angularBodyTest_smooth hW j
  have hfv := (shellObservation_smooth f hv (isCompact_roundShell Q zero_lt_one)
    (angularBodyTest_support W j) hsource).1
  have hdf : DifferentiableAt ℝ hfun z := by
    apply DifferentiableAt.sub
    · have h := hfv.contMDiffAt.comp z (hsm.contMDiffAt (U.isOpen.mem_nhds hz))
      exact h.contDiffAt.differentiableAt (by simp)
    · have h := hv.contMDiffAt.comp z ((roundShellCover_smooth Q).contMDiffAt
        (puncturedFourSpace.isOpen.mem_nhds (norm_pos_iff.mp (by linarith [(hu hz).1]))))
      exact h.contDiffAt.differentiableAt (by simp)
  have Hbound := shell_scalar_derivative_le_of_body_error hA hR H hε hφ hx (hu hz) hp (E j)
    (hdf.congr_of_eventuallyEq hhe)
  change |hfun z| < γ ∧ ‖fderiv ℝ hfun z‖ < γ
  refine ⟨(he hz) ▸ (hp ▸ (hB j).1.trans_le (min_le_left _ _)),?_⟩
  rw [← hhe.fderiv_eq]
  refine Hbound.trans_lt ((mul_lt_mul_of_pos_left (hB j).2 (by positivity)).trans_le ?_)
  have Hθ : θ ≤ A₀*γ/4 := min_le_right _ _
  rw [div_mul_eq_mul_div,div_le_iff₀ hA]
  nlinarith [mul_le_mul_of_nonneg_right hscale hγ.le]

end DifferentialGeometry.FourManifold
