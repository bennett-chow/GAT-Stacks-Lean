import IndexTheory.Geometry.CollarCylinderKernel4
import IndexTheory.Analysis.CutoffCommutatorBound

/-!
# The collar cutoff commutator

The `u`-derivative of the carried-over cylinder kernel, with its Gaussian bound, and the bound
`D e^{-δ²/16t}` on the cutoff commutator error on compact collar sets.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### The transported `u`-derivative of the cylinder kernel (APS step A2.4, commutator) -/

namespace Collar

section TransportedKernelDu
open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)

/-- The block-diagonal `u`-derivative of the cylinder kernel on the even and odd halves. -/
def cylBlockDu (t : ℝ) (q q' : ℝ × Y) :
    Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n →L[ℝ]
      Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n :=
  (apsCylinderKernelDu WY h oY t q q').prodMap (apsCylinderKernelOddDu WY h oY t q q')

/-- **The transported `u`-derivative of the cylinder kernel**
`∂_uK̃_t(x, x') = Emb⁺_x ∘ ∂_uK^cyl_t ∘ Extr⁺_{σ x'}` (the `u`-derivative in the collar
identification). -/
def cylKernel4Du (t : ℝ) (x x' : M) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  (embPlus WY WM h oY σ x).comp ((cylBlockDu WY h oY t (cylPoint σ x) (cylPoint σ x')).comp
    ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))))

variable {S : Set (Y × ℝ)} (hS : IsOpen S)
  (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {T : Set M} (hT : IsOpen T) (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσS : ∀ z ∈ T, σ z ∈ S)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
private theorem c9_pair :
    ContinuousOn (fun xx : M × M => (cylPoint σ xx.1, cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} := by
  have hσc : ContinuousOn σ T := hσ.continuousOn
  have hcyl : ContinuousOn (cylPoint σ) T := (hσc.snd.neg).prodMk hσc.fst
  exact (hcyl.comp continuousOn_fst fun xx hxx => hxx.1).prodMk
    (hcyl.comp continuousOn_snd fun xx hxx => hxx.2.1)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace M]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
private theorem c9_maps :
    Set.MapsTo (fun xx : M × M => (cylPoint σ xx.1, cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0}
      {pq : (ℝ × Y) × (ℝ × Y) | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} := fun xx hxx => by
  simp only [Set.mem_ofPred_eq, cylPoint]
  exact ⟨by linarith [hxx.2.2.1], by linarith [hxx.2.2.2]⟩

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
private theorem c9_even {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun xx : M × M =>
      apsCylinderKernelDu WY h oY t (cylPoint σ xx.1) (cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} :=
  ((continuousOn_apsCylinderKernel WY h oY ht ht1).2.2.1.comp (c9_pair σ hσ) (c9_maps σ)).congr
    fun _ _ => rfl

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
private theorem c9_odd {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun xx : M × M =>
      apsCylinderKernelOddDu WY h oY t (cylPoint σ xx.1) (cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} :=
  ((continuousOn_apsCylinderKernelOdd WY h oY ht ht1).2.2.1.comp (c9_pair σ hσ) (c9_maps σ)).congr
    fun _ _ => rfl

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
private theorem c9_block {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun xx : M × M => cylBlockDu WY h oY t (cylPoint σ xx.1) (cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} :=
  (ContinuousLinearMap.prodMapL ℝ (Whitney.Data.EvenFibre WY.n) (Whitney.Data.EvenFibre WY.n)
    (Whitney.Data.OddFibre WY.n) (Whitney.Data.OddFibre WY.n)).continuous.comp_continuousOn
    ((c9_even WY h oY σ hσ ht ht1).prodMk (c9_odd WY h oY σ hσ ht ht1)) |>.congr fun _ _ => rfl

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσS in
/-- **Continuity of the transported `u`-derivative kernel** on the collar part `{(σ x).2 ≤ 0}` of the
chart domain, for `0 < t ≤ 1`. -/
theorem continuousOn_cylKernel4Du {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun xx : M × M => cylKernel4Du WY WM h oY c σ t xx.1 xx.2)
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} := by
  have hσc : ContinuousOn σ T := hσ.continuousOn
  have hemb := continuousOn_embPlus WY WM h oY σ hT hσ
  have hext : ContinuousOn (fun x' => (extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))) T :=
    ContinuousOn.clm_prod' ((continuousOn_extrEven WY WM c hS hc).comp hσc hσS)
      ((continuousOn_extrOdd WY WM c hS hc).comp hσc hσS)
  exact (hemb.comp continuousOn_fst fun xx hxx => hxx.1).clm_comp
    ((c9_block WY h oY σ hσ ht ht1).clm_comp (hext.comp continuousOn_snd fun xx hxx => hxx.2.1))

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- **Gaussian bound for the transported `u`-derivative kernel**: for `0 < t ≤ 1` and collar points,
`‖K̃_t(x, x')‖ ≤ ‖Emb⁺_x‖ ‖Extr⁺_{σx'}‖ · K (1/t)^N e^{-(s-s')²/8t}`. -/
theorem exists_norm_cylKernel4Du_le :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x x' : M, (σ x).2 ≤ 0 → (σ x').2 ≤ 0 →
      ‖cylKernel4Du WY WM h oY c σ t x x'‖ ≤ ‖embPlus WY WM h oY σ x‖ *
        ‖(extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))‖ *
          (K * (1 / t) ^ N * Real.exp (-((σ x).2 - (σ x').2) ^ 2 / (8 * t))) := by
  obtain ⟨K₁, N₁, hK₁, hb₁⟩ := exists_norm_apsCylinderKernel_le WY h oY
  obtain ⟨K₂, N₂, hK₂, hb₂⟩ := exists_norm_apsCylinderKernelOdd_le WY h oY
  refine ⟨K₁ + K₂, N₁ + N₂, by positivity, fun t ht ht1 x x' hx hx' => ?_⟩
  have hu : (0 : ℝ) ≤ (cylPoint σ x).1 := by simp only [cylPoint]; linarith
  have hu' : (0 : ℝ) ≤ (cylPoint σ x').1 := by simp only [cylPoint]; linarith
  have he := (hb₁ t ht ht1 _ _ hu hu').2.2.1
  have ho := (hb₂ t ht ht1 _ _ hu hu').2.2.1
  have hsq : ((cylPoint σ x).1 - (cylPoint σ x').1) ^ 2 = ((σ x).2 - (σ x').2) ^ 2 := by
    simp only [cylPoint]; ring
  rw [hsq] at he ho
  have h1t : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hG := (Real.exp_pos (-((σ x).2 - (σ x').2) ^ 2 / (8 * t))).le
  have hp1 : (1 / t) ^ N₁ ≤ (1 / t) ^ (N₁ + N₂) := pow_le_pow_right₀ h1t (by omega)
  have hp2 : (1 / t) ^ N₂ ≤ (1 / t) ^ (N₁ + N₂) := pow_le_pow_right₀ h1t (by omega)
  have hblock : ‖cylBlockDu WY h oY t (cylPoint σ x) (cylPoint σ x')‖ ≤
      (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) * Real.exp (-((σ x).2 - (σ x').2) ^ 2 / (8 * t)) := by
    refine (ContinuousLinearMap.norm_prodMap_le' _ _).trans ?_
    have e1 : K₁ * (1 / t) ^ N₁ ≤ K₁ * (1 / t) ^ (N₁ + N₂) := mul_le_mul_of_nonneg_left hp1 hK₁
    have e2 : K₂ * (1 / t) ^ N₂ ≤ K₂ * (1 / t) ^ (N₁ + N₂) := mul_le_mul_of_nonneg_left hp2 hK₂
    nlinarith [mul_le_mul_of_nonneg_right e1 hG, mul_le_mul_of_nonneg_right e2 hG]
  unfold cylKernel4Du
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h2 := ContinuousLinearMap.opNorm_comp_le (cylBlockDu WY h oY t (cylPoint σ x) (cylPoint σ x'))
    ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x')))
  calc ‖embPlus WY WM h oY σ x‖ * ‖(cylBlockDu WY h oY t (cylPoint σ x) (cylPoint σ x')).comp
        ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x')))‖
      ≤ ‖embPlus WY WM h oY σ x‖ * (‖cylBlockDu WY h oY t (cylPoint σ x) (cylPoint σ x')‖ *
        ‖(extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖embPlus WY WM h oY σ x‖ * (((K₁ + K₂) * (1 / t) ^ (N₁ + N₂) *
          Real.exp (-((σ x).2 - (σ x').2) ^ 2 / (8 * t))) *
        ‖(extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))‖) := by gcongr
    _ = _ := by ring

end TransportedKernelDu

end Collar

/-! ### The collar commutator error is exponentially small (APS step A2.4)

On a compact part `C` of the collar (`s ≤ 0`), with cutoffs `ψ` (`ψ', ψ''` vanish for `u < a`) and
`φ` (vanishing for `u > c₀`), `a − c₀ ≥ δ > 0`, the commutator error of the cut-off transported
cylinder kernel, `φ(u') (ψ''(u) K̃_t + 2ψ'(u) ∂_uK̃_t)(x, x')`, is bounded by `C e^{-δ²/16t}` for
`0 < t ≤ 1`, uniformly on `C × C`. -/

namespace Collar

section CollarCommutator

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)
  {S : Set (Y × ℝ)} (hS : IsOpen S) (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {T : Set M} (hT : IsOpen T) (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσS : ∀ z ∈ T, σ z ∈ S)
  {C : Set M} (hC : IsCompact C) (hCT : C ⊆ T) (hCs : ∀ z ∈ C, (σ z).2 ≤ 0)

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσS hC hCT hCs in
/-- **Exponential smallness of the collar commutator error.** -/
theorem exists_norm_collarCommutator_le {δ a c₀ : ℝ} (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    {ψ' ψ'' φ : ℝ → ℝ} {Bψ Bφ : ℝ} (hψ' : ∀ u, |ψ' u| ≤ Bψ) (hψ'' : ∀ u, |ψ'' u| ≤ Bψ)
    (hφ : ∀ v, |φ v| ≤ Bφ) (hψsupp : ∀ u, u < a → ψ' u = 0 ∧ ψ'' u = 0)
    (hφsupp : ∀ v, c₀ < v → φ v = 0) (hB : 0 ≤ Bψ) (hBφ : 0 ≤ Bφ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ C, ∀ x' ∈ C,
      ‖φ (-(σ x').2) • (ψ'' (-(σ x).2) • cylKernel4 WY WM h oY c σ t x x' +
        (2 * ψ' (-(σ x).2)) • cylKernel4Du WY WM h oY c σ t x x')‖ ≤
        D * Real.exp (-(δ ^ 2 / 16) / t) := by
  obtain ⟨B₁, hB₁⟩ := hC.exists_bound_of_continuousOn
    ((continuousOn_embPlus WY WM h oY σ hT hσ).mono hCT)
  have hext : ContinuousOn (fun x' => (extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))) T :=
    ContinuousOn.clm_prod' ((continuousOn_extrEven WY WM c hS hc).comp hσ.continuousOn hσS)
      ((continuousOn_extrOdd WY WM c hS hc).comp hσ.continuousOn hσS)
  obtain ⟨B₂, hB₂⟩ := hC.exists_bound_of_continuousOn (hext.mono hCT)
  obtain ⟨K₁, N₁, hK₁, hb₁⟩ := exists_norm_cylKernel4_le WY WM h oY c σ
  obtain ⟨K₂, N₂, hK₂, hb₂⟩ := exists_norm_cylKernel4Du_le WY WM h oY c σ
  set B := max B₁ 0 * max B₂ 0 with hBdef
  set A := B * (K₁ + K₂) with hA
  have hB0 : 0 ≤ B := by positivity
  have hA0 : 0 ≤ A := by positivity
  set N := N₁ + N₂
  refine ⟨Bφ * (3 * Bψ * A * (N.factorial / (δ ^ 2 / 16) ^ N)), by positivity,
    fun t ht ht1 x hx x' hx' => ?_⟩
  let X := {z : M // z ∈ C}
  let pr : X → ℝ := fun z => -(σ z.1).2
  have h1t : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hgen : ∀ (Kn : ℝ) (Nn : ℕ), 0 ≤ Kn → Kn ≤ K₁ + K₂ → Nn ≤ N →
      ∀ (Q : M → M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n),
      (∀ z z' : M, (σ z).2 ≤ 0 → (σ z').2 ≤ 0 → ‖Q z z'‖ ≤ ‖embPlus WY WM h oY σ z‖ *
        ‖(extrEven WY WM c (σ z')).prod (extrOdd WY WM c (σ z'))‖ *
          (Kn * (1 / t) ^ Nn * Real.exp (-((σ z).2 - (σ z').2) ^ 2 / (4 * t))) ∨
        ‖Q z z'‖ ≤ ‖embPlus WY WM h oY σ z‖ *
        ‖(extrEven WY WM c (σ z')).prod (extrOdd WY WM c (σ z'))‖ *
          (Kn * (1 / t) ^ Nn * Real.exp (-((σ z).2 - (σ z').2) ^ 2 / (8 * t)))) →
      ∀ p q : X, ‖Q p.1 q.1‖ ≤ A * (1 / t) ^ N * Real.exp (-(pr p - pr q) ^ 2 / (8 * t)) := by
    intro Kn Nn hKn hKle hNle Q hQ p q
    have hsq : (pr p - pr q) ^ 2 = ((σ p.1).2 - (σ q.1).2) ^ 2 := by simp only [pr]; ring
    rw [hsq]
    have hE1 : ‖embPlus WY WM h oY σ p.1‖ ≤ max B₁ 0 := (hB₁ p.1 p.2).trans (le_max_left _ _)
    have hE2 : ‖(extrEven WY WM c (σ q.1)).prod (extrOdd WY WM c (σ q.1))‖ ≤ max B₂ 0 :=
      (hB₂ q.1 q.2).trans (le_max_left _ _)
    have hG8 := (Real.exp_pos (-((σ p.1).2 - (σ q.1).2) ^ 2 / (8 * t))).le
    have hG48 : Real.exp (-((σ p.1).2 - (σ q.1).2) ^ 2 / (4 * t)) ≤
        Real.exp (-((σ p.1).2 - (σ q.1).2) ^ 2 / (8 * t)) := by
      rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((σ p.1).2 - (σ q.1).2)]
    have hpow : (1 / t) ^ Nn ≤ (1 / t) ^ N := pow_le_pow_right₀ h1t hNle
    have hKt : Kn * (1 / t) ^ Nn ≤ (K₁ + K₂) * (1 / t) ^ N :=
      mul_le_mul hKle hpow (by positivity) (by linarith)
    have hmain : ‖Q p.1 q.1‖ ≤ ‖embPlus WY WM h oY σ p.1‖ *
        ‖(extrEven WY WM c (σ q.1)).prod (extrOdd WY WM c (σ q.1))‖ *
          (Kn * (1 / t) ^ Nn * Real.exp (-((σ p.1).2 - (σ q.1).2) ^ 2 / (8 * t))) := by
      rcases hQ p.1 q.1 (hCs p.1 p.2) (hCs q.1 q.2) with hq | hq
      · refine hq.trans ?_
        gcongr
      · exact hq
    refine hmain.trans ?_
    calc ‖embPlus WY WM h oY σ p.1‖ *
          ‖(extrEven WY WM c (σ q.1)).prod (extrOdd WY WM c (σ q.1))‖ *
          (Kn * (1 / t) ^ Nn * Real.exp (-((σ p.1).2 - (σ q.1).2) ^ 2 / (8 * t)))
        ≤ (max B₁ 0 * max B₂ 0) * ((K₁ + K₂) * (1 / t) ^ N *
            Real.exp (-((σ p.1).2 - (σ q.1).2) ^ 2 / (8 * t))) := by
          gcongr
      _ = A * (1 / t) ^ N * Real.exp (-((σ p.1).2 - (σ q.1).2) ^ 2 / (8 * t)) := by
          rw [hA, hBdef]; ring
  have hK : ∀ p q : X, ‖cylKernel4 WY WM h oY c σ t p.1 q.1‖ ≤
      A * (1 / t) ^ N * Real.exp (-(pr p - pr q) ^ 2 / (8 * t)) :=
    hgen K₁ N₁ hK₁ (by linarith) (by omega) _
      (fun z z' hz hz' => Or.inl ((hb₁ t ht ht1 z z' hz hz')))
  have hKu : ∀ p q : X, ‖cylKernel4Du WY WM h oY c σ t p.1 q.1‖ ≤
      A * (1 / t) ^ N * Real.exp (-(pr p - pr q) ^ 2 / (8 * t)) :=
    hgen K₂ N₂ hK₂ (by linarith) (by omega) _
      (fun z z' hz hz' => Or.inr ((hb₂ t ht ht1 z z' hz hz')))
  exact norm_cutoffCommutator_le hδ hac hψ' hψ'' hφ hψsupp hφsupp
    (K := fun p q : X => cylKernel4 WY WM h oY c σ t p.1 q.1)
    (Ku := fun p q : X => cylKernel4Du WY WM h oY c σ t p.1 q.1) pr ht hK hKu hA0 hB hBφ
    ⟨x, hx⟩ ⟨x', hx'⟩

end CollarCommutator

end Collar

end IndexTheory
