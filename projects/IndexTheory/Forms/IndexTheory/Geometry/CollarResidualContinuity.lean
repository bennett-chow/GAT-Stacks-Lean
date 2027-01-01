import IndexTheory.Geometry.CollarCommutatorD2Continuity
import IndexTheory.Geometry.CollarSupportedContinuity

/-! # Joint continuity of the actual squared residual kernels on a compact collar domain -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [T2Space M] in
private theorem continuousOn_cylPoint_neckPair :
    ContinuousOn (fun w : ℝ × M × M => (w.1, cylPoint c.symm w.2.1, cylPoint c.symm w.2.2))
      {w | w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target} := by
  have hσc := c.symm.contMDiffOn.continuousOn
  have hcyl : ContinuousOn (cylPoint c.symm) c.target := (hσc.snd.neg).prodMk hσc.fst
  exact continuous_fst.continuousOn.prodMk
    ((hcyl.comp (continuous_fst.comp continuous_snd).continuousOn fun w hw => hw.1).prodMk
      (hcyl.comp (continuous_snd.comp continuous_snd).continuousOn fun w hw => hw.2))

omit [T2Space M] in
/-- The actual transported positive squared residual is jointly continuous on collar points. -/
theorem continuousOn_cylCommutatorD2Kernel4_time {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun w : ℝ × M × M => cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ w.1 w.2.1 w.2.2)
      {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧
        (c.symm w.2.1).2 ≤ 0 ∧ (c.symm w.2.2).2 ≤ 0} := by
  have hb := continuousOn_cylCommutatorD2Block_time WY h oY hψ hB ht₀
  have hpair := (continuousOn_cylPoint_neckPair c).mono
    (t := {w : ℝ × M × M | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧
      (c.symm w.2.1).2 ≤ 0 ∧ (c.symm w.2.2).2 ≤ 0}) fun w hw => hw.2.1
  have hcblock := hb.comp hpair fun w hw =>
    ⟨hw.1, neg_nonneg.mpr hw.2.2.1, neg_nonneg.mpr hw.2.2.2⟩
  have htrans := continuousOn_transport_time WY WM h oY c c.symm
    c.open_source c.contMDiffOn c.open_target c.symm.contMDiffOn
    (fun z hz => c.toPartialEquiv.map_target hz)
    (D := {w : ℝ × M × M | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧
      (c.symm w.2.1).2 ≤ 0 ∧ (c.symm w.2.2).2 ≤ 0})
    (B := fun t q q' => cylCommutatorD2Block WY h oY ψ t q q')
    (fun w hw => hw.2.1) hcblock
  exact htrans

omit [T2Space M] in
/-- The actual transported adj squared residual is jointly continuous on collar points. -/
theorem continuousOn_cylAdjCommutatorD2Kernel4_time {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun w : ℝ × M × M => cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ w.1 w.2.1 w.2.2)
      {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧
        (c.symm w.2.1).2 ≤ 0 ∧ (c.symm w.2.2).2 ≤ 0} := by
  have hb := continuousOn_cylAdjCommutatorD2Block_time WY h oY hψ hB ht₀
  have hpair := (continuousOn_cylPoint_neckPair c).mono
    (t := {w : ℝ × M × M | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧
      (c.symm w.2.1).2 ≤ 0 ∧ (c.symm w.2.2).2 ≤ 0}) fun w hw => hw.2.1
  have hcblock := hb.comp hpair fun w hw =>
    ⟨hw.1, neg_nonneg.mpr hw.2.2.1, neg_nonneg.mpr hw.2.2.2⟩
  have htrans := continuousOn_transport_time WY WM h oY.opposite c c.symm
    c.open_source c.contMDiffOn c.open_target c.symm.contMDiffOn
    (fun z hz => c.toPartialEquiv.map_target hz)
    (D := {w : ℝ × M × M | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧
      (c.symm w.2.1).2 ≤ 0 ∧ (c.symm w.2.2).2 ≤ 0})
    (B := fun t q q' => cylAdjCommutatorD2Block WY h oY ψ t q q')
    (fun w hw => hw.2.1) hcblock
  exact htrans


private theorem cutoff_iterate_deriv_zero_off {ψ : ℝ → ℝ} {R ε : ℝ}
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0) :
    ∀ j : ℕ, ∀ u ∈ {u : ℝ | R / 2 < u ∨ u < -ε}, deriv^[j] ψ u = 0 := by
  have hO : IsOpen {u : ℝ | R / 2 < u ∨ u < -ε} :=
    (isOpen_lt continuous_const continuous_id).union (isOpen_lt continuous_id continuous_const)
  intro j
  induction j with
  | zero => exact fun u hu => hu.elim (hψ0 u) (hψε u)
  | succ j ih =>
    intro u hu
    rw [Function.iterate_succ_apply']
    exact deriv_eq_zero_of_eqOn_zero hO ih hu

/-- The actual positive squared collar residual is jointly continuous on the whole
domain, including points outside the collar chart. -/
private theorem continuousOn_weighted_cylCommutatorD2Kernel4_Icc {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B R ε : ℝ} (hε : 0 < ε) (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ : Continuous ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun w : ℝ × M × M =>
      (neckWeight c (fun _ => 1) w.2.1 * neckWeight c ϕ w.2.2) •
        cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ w.1 w.2.1 w.2.2) (Icc t₀ 1 ×ˢ (K ×ˢ K)) := by
  apply continuousOn_collarKernel_of_support c hε hwS hKs (J := Icc t₀ 1)
    (G := fun t x y => (neckWeight c (fun _ => 1) x * neckWeight c ϕ y) •
      cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x y)
  · have hr : Continuous (fun w : ℝ × M × M => neckWeight c ϕ w.2.2) :=
      (continuous_neckWeight c hϕ hϕ0 hϕε hwS).comp (continuous_snd.comp continuous_snd)
    have hk := continuousOn_cylCommutatorD2Kernel4_time WY WM h oY c hψ hB ht₀
    refine (hr.continuousOn.smul hk).congr fun w hw => ?_
    change (neckWeight c (fun _ => 1) w.2.1 * neckWeight c ϕ w.2.2) •
      cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ w.1 w.2.1 w.2.2 =
      neckWeight c ϕ w.2.2 • cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ w.1 w.2.1 w.2.2
    simp only [neckWeight, hw.2.1.1, ↓reduceIte, one_mul]
  · intro t ht x y hx
    by_cases hxt : x ∈ c.target
    · have hout : (c.symm x).2 < -R / 2 ∨ ε < (c.symm x).2 := by
        by_contra hn
        push Not at hn
        exact hx ⟨c.symm x, ⟨mem_univ _, hn.1, hn.2⟩, c.toPartialEquiv.right_inv hxt⟩
      have hq : ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ (cylPoint c.symm x).1 = 0 := fun j _ =>
        cutoff_iterate_deriv_zero_off hψ0 hψε j _ (by
          show R / 2 < -(c.symm x).2 ∨ -(c.symm x).2 < -ε
          rcases hout with hx | hx
          · left; linarith
          · right; linarith)
      unfold cylCommutatorD2Kernel4
      rw [cylCommutatorD2Block_eq_zero WY h oY hψ (lt_of_lt_of_le ht₀ ht.1) hq]
      simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, smul_zero]
    · simp only [neckWeight, hxt, ↓reduceIte, zero_mul, zero_smul]
  · intro t ht x y hy
    rw [neckWeight_eq_zero_of_not_mem c hϕ0 hϕε hy, mul_zero, zero_smul]

/-- The actual adj squared collar residual is jointly continuous on the whole
domain, including points outside the collar chart. -/
private theorem continuousOn_weighted_cylAdjCommutatorD2Kernel4_Icc {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B R ε : ℝ} (hε : 0 < ε) (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ : Continuous ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun w : ℝ × M × M =>
      (neckWeight c (fun _ => 1) w.2.1 * neckWeight c ϕ w.2.2) •
        cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ w.1 w.2.1 w.2.2) (Icc t₀ 1 ×ˢ (K ×ˢ K)) := by
  apply continuousOn_collarKernel_of_support c hε hwS hKs (J := Icc t₀ 1)
    (G := fun t x y => (neckWeight c (fun _ => 1) x * neckWeight c ϕ y) •
      cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x y)
  · have hr : Continuous (fun w : ℝ × M × M => neckWeight c ϕ w.2.2) :=
      (continuous_neckWeight c hϕ hϕ0 hϕε hwS).comp (continuous_snd.comp continuous_snd)
    have hk := continuousOn_cylAdjCommutatorD2Kernel4_time WY WM h oY c hψ hB ht₀
    refine (hr.continuousOn.smul hk).congr fun w hw => ?_
    change (neckWeight c (fun _ => 1) w.2.1 * neckWeight c ϕ w.2.2) •
      cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ w.1 w.2.1 w.2.2 =
      neckWeight c ϕ w.2.2 • cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ w.1 w.2.1 w.2.2
    simp only [neckWeight, hw.2.1.1, ↓reduceIte, one_mul]
  · intro t ht x y hx
    by_cases hxt : x ∈ c.target
    · have hout : (c.symm x).2 < -R / 2 ∨ ε < (c.symm x).2 := by
        by_contra hn
        push Not at hn
        exact hx ⟨c.symm x, ⟨mem_univ _, hn.1, hn.2⟩, c.toPartialEquiv.right_inv hxt⟩
      have hq : ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ (cylPoint c.symm x).1 = 0 := fun j _ =>
        cutoff_iterate_deriv_zero_off hψ0 hψε j _ (by
          show R / 2 < -(c.symm x).2 ∨ -(c.symm x).2 < -ε
          rcases hout with hx | hx
          · left; linarith
          · right; linarith)
      unfold cylAdjCommutatorD2Kernel4
      rw [cylAdjCommutatorD2Block_eq_zero WY h oY hψ (lt_of_lt_of_le ht₀ ht.1) hq]
      simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, smul_zero]
    · simp only [neckWeight, hxt, ↓reduceIte, zero_mul, zero_smul]
  · intro t ht x y hy
    rw [neckWeight_eq_zero_of_not_mem c hϕ0 hϕε hy, mul_zero, zero_smul]


private theorem continuousOn_of_positive_time_intervals {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] {f : ℝ × X → F} {S : Set X}
    (hf : ∀ t₀, 0 < t₀ → ContinuousOn f (Icc t₀ 1 ×ˢ S)) :
    ContinuousOn f (Ioo 0 1 ×ˢ S) := by
  intro z hz
  have hc := hf (z.1 / 2) (half_pos hz.1.1) z ⟨⟨by linarith [hz.1.1], hz.1.2.le⟩, hz.2⟩
  apply hc.mono_of_mem_nhdsWithin
  have hO : {w : ℝ × X | z.1 / 2 < w.1} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds
      (show z.1 / 2 < z.1 by linarith [hz.1.1])
  filter_upwards [nhdsWithin_le_nhds hO, self_mem_nhdsWithin] with w hw hws
  exact ⟨⟨hw.le, hws.1.2.le⟩, hws.2⟩

/-- The actual positive squared residual kernel is jointly continuous for all
positive construction times on the whole domain, including outside the collar chart. -/
theorem continuousOn_weighted_cylCommutatorD2Kernel4 {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B R ε : ℝ} (hε : 0 < ε) (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ : Continuous ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0) :
    ContinuousOn (fun w : ℝ × M × M =>
      (neckWeight c (fun _ => 1) w.2.1 * neckWeight c ϕ w.2.2) •
        cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ w.1 w.2.1 w.2.2) (Ioo 0 1 ×ˢ (K ×ˢ K)) :=
  continuousOn_of_positive_time_intervals fun _ ht₀ =>
    continuousOn_weighted_cylCommutatorD2Kernel4_Icc WY WM h oY c hψ hε hB hψ0 hψε hϕ hϕ0 hϕε hwS hKs ht₀

/-- The actual adj squared residual kernel is jointly continuous for all
positive construction times on the whole domain, including outside the collar chart. -/
theorem continuousOn_weighted_cylAdjCommutatorD2Kernel4 {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B R ε : ℝ} (hε : 0 < ε) (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ : Continuous ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0) :
    ContinuousOn (fun w : ℝ × M × M =>
      (neckWeight c (fun _ => 1) w.2.1 * neckWeight c ϕ w.2.2) •
        cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ w.1 w.2.1 w.2.2) (Ioo 0 1 ×ˢ (K ×ˢ K)) :=
  continuousOn_of_positive_time_intervals fun _ ht₀ =>
    continuousOn_weighted_cylAdjCommutatorD2Kernel4_Icc WY WM h oY c hψ hε hB hψ0 hψε hϕ hϕ0 hϕε hwS hKs ht₀

end IndexTheory.Collar
