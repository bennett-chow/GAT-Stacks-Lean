import IndexTheory.Index.C2GraphContinuity
import IndexTheory.Index.SmoothTestCarleman
import IndexTheory.Index.C2CompactApproximation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.C2WeightedGraph
open Set Filter MeasureTheory C2GraphContinuity WeightedDivergence WeightedDivergenceEnergy
  DivergencePrincipal ExponentialPrincipal ScalarPrincipalCutoff
open scoped ContDiff Topology InnerProductSpace
variable {d : ℕ} {F T : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- Keep the two first-order coefficient families separate, so no Gram
derivative or weight drift can be hidden by an index rearrangement. -/
abbrev JetIndex (d : ℕ) := (Fin d × Fin d) ⊕ ((Fin d × Fin d) ⊕ ((Fin d × Fin d) ⊕ Unit))

def jet (e : Fin d → E) (w : E → F) : JetIndex d → E → F :=
  Sum.elim (fun ij x => fderiv ℝ (fun y => fderiv ℝ w y (e ij.2)) x (e ij.1))
    (Sum.elim (fun ij x => fderiv ℝ w x (e ij.2))
      (Sum.elim (fun ij x => fderiv ℝ w x (e ij.2)) (fun _ => w)))

def coefficient (G : E → Fin d → Fin d → ℝ) (e : Fin d → E)
    (φ : E → ℝ) (τ : ℝ) : JetIndex d → E → ℝ :=
  Sum.elim (fun ij x => G x ij.1 ij.2)
    (Sum.elim (fun ij x => fderiv ℝ (fun y => G y ij.1 ij.2) x (e ij.1))
      (Sum.elim (fun ij x => 2*τ*G x ij.1 ij.2*fderiv ℝ φ x (e ij.1))
        (fun _ x => τ^2*energy G e φ x+τ*divergence G e φ x)))

/-- The literal weighted divergence operator is a finite expression in the
actual value, first and ordered second jets, at exactly C2 regularity. -/
theorem weighted_eq_sum (G : E → Fin d → Fin d → ℝ) (e : Fin d → E)
    (φ : E → ℝ) (τ : ℝ) (w : E → F) {x : E}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hGs : ∀ i j, G x i j=G x j i)
    (hφ : ContDiffAt ℝ 2 φ x) (hw : ContDiffAt ℝ 2 w x) :
    weighted G e φ τ w x = ∑ k, coefficient G e φ τ k x • jet e w k x := by
  rw [decomposition G e τ hG hGs hφ hw,symmetricPart,
    weightField_transport G e w hG hGs hφ,divergence_eq G e hG hw]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique,
    coefficient,jet,Sum.elim_inl,Sum.elim_inr,ScalarPrincipalCutoff.principal,correction,drift,Finset.smul_sum,smul_add,
    add_smul,smul_smul,mul_assoc,mul_left_comm]
  abel

theorem jet_support (e : Fin d → E) (w : E → F) (k : JetIndex d) :
    tsupport (jet e w k) ⊆ tsupport w := by
  rcases k with ij | k
  · exact (tsupport_fderiv_apply_subset ℝ (e ij.1)).trans (tsupport_fderiv_apply_subset ℝ (e ij.2))
  · rcases k with ij | k
    · exact tsupport_fderiv_apply_subset ℝ (e ij.2)
    · rcases k with ij | a
      · exact tsupport_fderiv_apply_subset ℝ (e ij.2)
      · exact Subset.rfl

theorem jet_continuous (e : Fin d → E) (w : E → F) (hw : ContDiff ℝ 2 w) (k : JetIndex d) :
    Continuous (jet e w k) := by
  have hfirst (i : Fin d) : ContDiff ℝ 1 (fun x => fderiv ℝ w x (e i)) :=
    (hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rcases k with ij | k
  · exact ((hfirst ij.2).continuous_fderiv (by simp)).clm_apply continuous_const
  · rcases k with ij | k
    · exact (hfirst ij.2).continuous
    · rcases k with ij | a
      · exact (hfirst ij.2).continuous
      · exact hw.continuous

/-- Supported global equality uses zero germs off the original coefficient
domain; no arbitrary global smoothness extension is asserted. -/
theorem weighted_eq_sum_supported {Ω : Set E}
    (G : E → Fin d → Fin d → ℝ) (e : Fin d → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j=G x j i)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (w : E → F) (hw : ContDiff ℝ 2 w) (hs : tsupport w ⊆ Ω) (x : E) :
    weighted G e φ τ w x = ∑ k, coefficient G e φ τ k x • jet e w k x := by
  by_cases hx : x ∈ Ω
  · exact weighted_eq_sum G e φ τ w (fun i j => (hG x hx i j).differentiableAt (by simp))
      (hGs x) (hφ.contDiffAt.of_le (by simp)) hw.contDiffAt
  · have hn : x ∉ tsupport w := fun h => hx (hs h)
    have hz : weighted G e φ τ w x=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (weighted_support G e φ τ w h))
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [image_eq_zero_of_notMem_tsupport (fun h => hn (jet_support e w k h)),smul_zero]

private theorem partial_smoothAt {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem coefficient_smooth {Ω : Set E}
    (G : E → Fin d → Fin d → ℝ) (e : Fin d → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ) (k : JetIndex d) :
    ContDiffOn ℝ ∞ (coefficient G e φ τ k) Ω := by
  intro x hx
  have hdφ (i : Fin d) := partial_smoothAt (x := x) hφ.contDiffAt (e i)
  have hP : ContDiffAt ℝ ∞ (divergence G e φ) x := by
    unfold divergence
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact partial_smoothAt ((hG x hx i j).smul (hdφ j)) (e i)
  have hE : ContDiffAt ℝ ∞ (energy G e φ) x := by
    unfold energy
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact ((hG x hx i j).mul (hdφ i)).mul (hdφ j)
  apply ContDiffAt.contDiffWithinAt
  rcases k with ij | k
  · exact hG x hx ij.1 ij.2
  · rcases k with ij | k
    · exact partial_smoothAt (hG x hx ij.1 ij.2) (e ij.1)
    · rcases k with ij | a
      · exact ((contDiffAt_const.mul (hG x hx ij.1 ij.2)).mul (hdφ ij.1))
      · exact (contDiffAt_const.mul hE).add (contDiffAt_const.mul hP)

/-- Simultaneous actual jets give energy convergence for the FULL weighted
divergence operator, including every derivative-Gram, drift and value term. -/
theorem tendsto_weighted_energy {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (G : E → Fin d → Fin d → ℝ) (e : Fin d → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j=G x j i)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    {l : Filter T} {u : T → E → F} {u₀ : E → F}
    (hu : ∀ᶠ t in l, ContDiff ℝ 2 (u t) ∧ tsupport (u t) ⊆ K)
    (hu₀ : ContDiff ℝ 2 u₀) (hs₀ : tsupport u₀ ⊆ K)
    (hlim : ∀ k, Tendsto (fun t => eLpNorm (jet e (u t) k-jet e u₀ k) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, ‖weighted G e φ τ (u t) x‖^2) l
      (𝓝 (∫ x, ‖weighted G e φ τ u₀ x‖^2)) := by
  have h := tendsto_finite_coefficient_energy hK hΩ hKΩ (coefficient G e φ τ)
    (coefficient_smooth G e hG φ hφ τ)
    (hu.mono fun t ht k => ⟨jet_continuous e (u t) ht.1 k,(jet_support e (u t) k).trans ht.2⟩)
    (fun k => ⟨jet_continuous e u₀ hu₀ k,(jet_support e u₀ k).trans hs₀⟩) hlim
  have he₀ (x : E) : weighted G e φ τ u₀ x =
      ∑ k, coefficient G e φ τ k x • jet e u₀ k x :=
    weighted_eq_sum_supported G e hG hGs φ hφ τ u₀ hu₀ (hs₀.trans hKΩ) x
  simp_rw [← he₀] at h
  apply h.congr'
  filter_upwards [hu] with t ht
  simp_rw [weighted_eq_sum_supported G e hG hGs φ hφ τ (u t) ht.1 (ht.2.trans hKΩ)]

theorem weighted_memLp {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (G : E → Fin d → Fin d → ℝ) (e : Fin d → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j=G x j i)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (u : E → F) (hu : ContDiff ℝ 2 u) (hs : tsupport u ⊆ K) :
    MemLp (weighted G e φ τ u) 2 volume := by
  have he : weighted G e φ τ u = fun x => ∑ k, coefficient G e φ τ k x • jet e u k x :=
    funext fun x => weighted_eq_sum_supported G e hG hGs φ hφ τ u hu (hs.trans hKΩ) x
  rw [he]
  exact memLp_finsetSum Finset.univ fun k _ =>
    memLp_supported_coefficient hK hΩ hKΩ (coefficient G e φ τ k)
      (coefficient_smooth G e hG φ hφ τ k) (jet e u k)
      (jet_continuous e u hu k) ((jet_support e u k).trans hs)

private theorem first_memLp {K : Set E} (hK : IsCompact K)
    (u : E → F) (hu : ContDiff ℝ 2 u) (hs : tsupport u ⊆ K) (v : E) :
    MemLp (fun x => fderiv ℝ u x v) 2 volume :=
  ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs))

theorem tendsto_gradient_energy {K : Set E} (hK : IsCompact K) (e : Fin d → E)
    {l : Filter T} {u : T → E → F} {u₀ : E → F}
    (hu : ∀ᶠ t in l, ContDiff ℝ 2 (u t) ∧ tsupport (u t) ⊆ K)
    (hu₀ : ContDiff ℝ 2 u₀) (hs₀ : tsupport u₀ ⊆ K)
    (hlim : ∀ i, Tendsto (fun t => eLpNorm
      (fun x => fderiv ℝ (u t) x (e i)-fderiv ℝ u₀ x (e i)) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, ∑ i, ‖fderiv ℝ (u t) x (e i)‖^2) l
      (𝓝 (∫ x, ∑ i, ‖fderiv ℝ u₀ x (e i)‖^2)) := by
  have hi (i : Fin d) := tendsto_integral_norm_sq_eventually
    (hu.mono fun t ht => first_memLp hK (u t) ht.1 ht.2 (e i))
    (first_memLp hK u₀ hu₀ hs₀ (e i)) (hlim i)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hi i)
  rw [← integral_finsetSum _ (fun i _ => (first_memLp hK u₀ hu₀ hs₀ (e i)).norm.integrable_sq)] at hsum
  apply hsum.congr'
  filter_upwards [hu] with t ht
  exact (integral_finsetSum _ (fun i _ => (first_memLp hK (u t) ht.1 ht.2 (e i)).norm.integrable_sq)).symm

/-- Construct one compactly supported smooth family and all THREE energies
needed to pass the Carleman estimate to the actual C2 input. No approximation
or weighted-operator convergence premise is supplied. -/
theorem exists_supported_energy_approximation [FiniteDimensional ℝ F]
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (G : E → Fin d → Fin d → ℝ)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j=G x j i)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (u : E → F) (hu : ContDiff ℝ 2 u) (hs : tsupport u ⊆ K) :
    ∃ v : ℝ → E → F, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set E,
      IsCompact L ∧ K ⊆ L ∧ L ⊆ Ω ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → ContDiff ℝ ∞ (v ε) ∧ tsupport (v ε) ⊆ L) ∧
      Tendsto (fun ε => ∫ x, ‖weighted G dirs φ τ (v ε) x‖^2) (𝓝[>] 0)
        (𝓝 (∫ x, ‖weighted G dirs φ τ u x‖^2)) ∧
      Tendsto (fun ε => ∫ x, ∑ i, ‖fderiv ℝ (v ε) x (dirs i)‖^2) (𝓝[>] 0)
        (𝓝 (∫ x, ∑ i, ‖fderiv ℝ u x (dirs i)‖^2)) ∧
      Tendsto (fun ε => ∫ x, ‖v ε x‖^2) (𝓝[>] 0) (𝓝 (∫ x, ‖u x‖^2)) := by
  obtain ⟨v,ε₀,hε₀,L,hL,hKL,hLΩ,hv,h0,h1,h2⟩ :=
    C2CompactApproximation.exists_supported_c2_approximation hK hΩ hKΩ u hu hs
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, ContDiff ℝ 2 (v ε) ∧ tsupport (v ε) ⊆ L := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    exact ⟨(hv ε hε hεlt).1.of_le (by simp),(hv ε hε hεlt).2⟩
  have hsL := hs.trans hKL
  have hjlim (k : JetIndex d) : Tendsto
      (fun ε => eLpNorm (jet dirs (v ε) k-jet dirs u k) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    rcases k with ij | k
    · exact h2 ij.2 ij.1
    · rcases k with ij | k
      · exact h1 ij.2
      · rcases k with ij | a
        · exact h1 ij.2
        · exact h0
  refine ⟨v,ε₀,hε₀,L,hL,hKL,hLΩ,hv,
    tendsto_weighted_energy hL hΩ hLΩ G dirs hG hGs φ hφ τ hevent hu hsL hjlim,
    tendsto_gradient_energy hL dirs hevent hu hsL h1,?_⟩
  apply tendsto_integral_norm_sq_eventually _
    (hu.continuous.memLp_of_hasCompactSupport (hL.of_isClosed_subset (isClosed_tsupport u) hsL)) h0
  filter_upwards [hevent] with ε hε
  exact hε.1.continuous.memLp_of_hasCompactSupport (hL.of_isClosed_subset (isClosed_tsupport _) hε.2)

end IndexTheory.Index.C2WeightedGraph
#lint- only unusedArguments simpNF synTaut
