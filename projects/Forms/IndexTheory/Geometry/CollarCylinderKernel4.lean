import IndexTheory.Geometry.CollarOmegaPlusWhitney

/-!
# The cylinder heat kernel carried to the four-manifold

The even and odd APS cylinder kernels, combined block-diagonally and conjugated by the collar
embedding and extraction maps, give a kernel on all forms of the four-manifold in Whitney
coordinates near the boundary, continuous on the collar for `0 < t ≤ 1`, with the uniform
Gaussian bound inherited from the cylinder.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### Continuity of the collar maps (APS step A2.4(a)) -/

theorem ContinuousOn.clm_prod' {X : Type*} [TopologicalSpace X]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : X → E →L[ℝ] F} {B : X → E →L[ℝ] G} {s : Set X}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun p => (A p).prod (B p)) s :=
  (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).continuous.comp_continuousOn
    (hA.prodMk hB)

namespace Collar

section CollarMapsContinuity

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)

private theorem c5_pre_cont {X : Type*} [TopologicalSpace X] {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (k : ℕ) {A : X → V₁ →L[ℝ] V₂} {s : Set X} (hA : ContinuousOn A s) :
    ContinuousOn (fun p => pre k (A p)) s :=
  (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ) (E := V₁) (F := V₂)
    (G := ℝ) (ι := Fin k)).comp_continuousOn hA

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem continuousOn_extrEven {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S) :
    ContinuousOn (extrEven WY WM c) S := by
  have hn := Whitney.continuousOn_neckSpace WY WM c hS hc
  exact ContinuousOn.clm_prod' ((c5_pre_cont 0 hn).clm_comp continuousOn_const)
    ((c5_pre_cont 2 hn).clm_comp continuousOn_const)

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem continuousOn_extrOdd {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S) :
    ContinuousOn (extrOdd WY WM c) S := by
  have hn := Whitney.continuousOn_neckSpace WY WM c hS hc
  exact ContinuousOn.clm_prod' ((c5_pre_cont 1 hn).clm_comp continuousOn_const)
    ((c5_pre_cont 3 hn).clm_comp continuousOn_const).neg

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem continuousOn_embPlus {T : Set M} (hT : IsOpen T)
    (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T) :
    ContinuousOn (embPlus WY WM h oY σ) T := by
  have hL : ContinuousOn (fun x => WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) T :=
    WM.continuousOn_mapCoord hT (WY.smooth_e.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hσ))
  have hθ : ContinuousOn (fun x => WM.mapCoord (Prod.snd ∘ σ) x) T :=
    WM.continuousOn_mapCoord hT (contMDiff_snd.comp_contMDiffOn hσ)
  have hy : ContinuousOn (fun x => (σ x).1) T := hσ.continuousOn.fst
  have hW : ∀ k, ContinuousOn (fun x => Whitney.wedgeCoord k (WM.mapCoord (Prod.snd ∘ σ) x)) T :=
    fun k => (Whitney.continuous_wedgeCoord k).comp_continuousOn hθ
  have hO : ∀ {k l : ℕ} (Sop : DifferentialForm (𝓡 3) Y k →ₗ[ℝ] DifferentialForm (𝓡 3) Y l),
      ContinuousOn (fun x => WY.opCoord Sop (σ x).1) T :=
    fun Sop => (WY.continuous_opCoord Sop).comp_continuousOn hy
  have hP : ∀ k, ContinuousOn (fun x => pre k (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x)) T :=
    fun k => c5_pre_cont k hL
  refine ContinuousOn.clm_prod' ((hP 0).clm_comp continuousOn_const)
    (ContinuousOn.clm_prod'
      (((hP 1).clm_comp continuousOn_const).add
        ((hW 0).clm_comp ((hP 0).clm_comp ((hO _).clm_comp continuousOn_const))))
      (ContinuousOn.clm_prod'
        (((hP 2).clm_comp continuousOn_const).add
          ((hW 1).clm_comp ((hP 1).clm_comp ((hO _).clm_comp continuousOn_const))))
        (ContinuousOn.clm_prod'
          (((hP 3).clm_comp continuousOn_const).neg.add
            ((hW 2).clm_comp ((hP 2).clm_comp ((hO _).clm_comp continuousOn_const))))
          ((hW 3).clm_comp ((hP 3).clm_comp ((hO _).clm_comp continuousOn_const))))))

end CollarMapsContinuity

end Collar

/-! ### The APS cylinder kernel carried to the four-dimensional Whitney fibre (APS step A2.4)

On the collar `x = c(y, s)`, `s ≤ 0`, with inward coordinate `u = -s`, the cylinder kernels of the
even and odd halves are carried to `Λ•V_M*` by the collar maps:
`K̃_t(x, x') = Emb⁺_x ∘ (K^ev_t ⊕ K^odd_t)((u, y), (u', y')) ∘ Extr⁺_{σ x'}`.
It is continuous on the collar part of the chart domain and inherits the Gaussian bounds. -/

theorem ContinuousLinearMap.norm_prodMap_le' {M₁ M₂ M₃ M₄ : Type*} [NormedAddCommGroup M₁]
    [NormedSpace ℝ M₁] [NormedAddCommGroup M₂] [NormedSpace ℝ M₂] [NormedAddCommGroup M₃]
    [NormedSpace ℝ M₃] [NormedAddCommGroup M₄] [NormedSpace ℝ M₄]
    (f : M₁ →L[ℝ] M₂) (g : M₃ →L[ℝ] M₄) : ‖f.prodMap g‖ ≤ ‖f‖ + ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  change ‖(f p.1, g p.2)‖ ≤ _
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · calc ‖f p.1‖ ≤ ‖f‖ * ‖p.1‖ := f.le_opNorm _
      _ ≤ (‖f‖ + ‖g‖) * ‖p‖ :=
        mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) (norm_fst_le p) (norm_nonneg _)
          (by positivity)
  · calc ‖g p.2‖ ≤ ‖g‖ * ‖p.2‖ := g.le_opNorm _
      _ ≤ (‖f‖ + ‖g‖) * ‖p‖ :=
        mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) (norm_snd_le p) (norm_nonneg _)
          (by positivity)

namespace Collar

section TransportedKernel
open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)

/-- The cylinder point `(u, y) = (-s, y)` of a collar point with `σ x = (y, s)`. -/
def cylPoint (x : M) : ℝ × Y := (-(σ x).2, (σ x).1)

/-- The block-diagonal cylinder kernel on the even and odd halves. -/
def cylBlock (t : ℝ) (q q' : ℝ × Y) :
    Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n →L[ℝ]
      Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n :=
  (apsCylinderKernel WY h oY t q q').prodMap (apsCylinderKernelOdd WY h oY t q q')

/-- **The transported APS cylinder kernel** `K̃_t(x, x') = Emb⁺_x ∘ K^cyl_t ∘ Extr⁺_{σ x'}`. -/
def cylKernel4 (t : ℝ) (x x' : M) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  (embPlus WY WM h oY σ x).comp ((cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x')).comp
    ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))))

variable {S : Set (Y × ℝ)} (hS : IsOpen S)
  (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {T : Set M} (hT : IsOpen T) (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσS : ∀ z ∈ T, σ z ∈ S)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
private theorem c6_pair :
    ContinuousOn (fun xx : M × M => (cylPoint σ xx.1, cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} := by
  have hσc : ContinuousOn σ T := hσ.continuousOn
  have hcyl : ContinuousOn (cylPoint σ) T := (hσc.snd.neg).prodMk hσc.fst
  exact (hcyl.comp continuousOn_fst fun xx hxx => hxx.1).prodMk
    (hcyl.comp continuousOn_snd fun xx hxx => hxx.2.1)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace M]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
private theorem c6_maps :
    Set.MapsTo (fun xx : M × M => (cylPoint σ xx.1, cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0}
      {pq : (ℝ × Y) × (ℝ × Y) | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} := fun xx hxx => by
  simp only [Set.mem_ofPred_eq, cylPoint]
  exact ⟨by linarith [hxx.2.2.1], by linarith [hxx.2.2.2]⟩

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
private theorem c6_even {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun xx : M × M =>
      apsCylinderKernel WY h oY t (cylPoint σ xx.1) (cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} :=
  ((continuousOn_apsCylinderKernel WY h oY ht ht1).1.comp (c6_pair σ hσ) (c6_maps σ)).congr
    fun _ _ => rfl

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
private theorem c6_odd {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun xx : M × M =>
      apsCylinderKernelOdd WY h oY t (cylPoint σ xx.1) (cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} :=
  ((continuousOn_apsCylinderKernelOdd WY h oY ht ht1).1.comp (c6_pair σ hσ) (c6_maps σ)).congr
    fun _ _ => rfl

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
private theorem c6_block {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun xx : M × M => cylBlock WY h oY t (cylPoint σ xx.1) (cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} :=
  (ContinuousLinearMap.prodMapL ℝ (Whitney.Data.EvenFibre WY.n) (Whitney.Data.EvenFibre WY.n)
    (Whitney.Data.OddFibre WY.n) (Whitney.Data.OddFibre WY.n)).continuous.comp_continuousOn
    ((c6_even WY h oY σ hσ ht ht1).prodMk (c6_odd WY h oY σ hσ ht ht1)) |>.congr fun _ _ => rfl

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσS in
/-- **Continuity of the transported cylinder kernel** on the collar part `{(σ x).2 ≤ 0}` of the
chart domain, for `0 < t ≤ 1`. -/
theorem continuousOn_cylKernel4 {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun xx : M × M => cylKernel4 WY WM h oY c σ t xx.1 xx.2)
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} := by
  have hσc : ContinuousOn σ T := hσ.continuousOn
  have hemb := continuousOn_embPlus WY WM h oY σ hT hσ
  have hext : ContinuousOn (fun x' => (extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))) T :=
    ContinuousOn.clm_prod' ((continuousOn_extrEven WY WM c hS hc).comp hσc hσS)
      ((continuousOn_extrOdd WY WM c hS hc).comp hσc hσS)
  exact (hemb.comp continuousOn_fst fun xx hxx => hxx.1).clm_comp
    ((c6_block WY h oY σ hσ ht ht1).clm_comp (hext.comp continuousOn_snd fun xx hxx => hxx.2.1))

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- **Gaussian bound for the transported cylinder kernel**: for `0 < t ≤ 1` and collar points,
`‖K̃_t(x, x')‖ ≤ ‖Emb⁺_x‖ ‖Extr⁺_{σx'}‖ · K (1/t)^N e^{-(s-s')²/4t}`. -/
theorem exists_norm_cylKernel4_le :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x x' : M, (σ x).2 ≤ 0 → (σ x').2 ≤ 0 →
      ‖cylKernel4 WY WM h oY c σ t x x'‖ ≤ ‖embPlus WY WM h oY σ x‖ *
        ‖(extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))‖ *
          (K * (1 / t) ^ N * Real.exp (-((σ x).2 - (σ x').2) ^ 2 / (4 * t))) := by
  obtain ⟨K₁, N₁, hK₁, hb₁⟩ := exists_norm_apsCylinderKernel_le WY h oY
  obtain ⟨K₂, N₂, hK₂, hb₂⟩ := exists_norm_apsCylinderKernelOdd_le WY h oY
  refine ⟨K₁ + K₂, N₁ + N₂, by positivity, fun t ht ht1 x x' hx hx' => ?_⟩
  have hu : (0 : ℝ) ≤ (cylPoint σ x).1 := by simp only [cylPoint]; linarith
  have hu' : (0 : ℝ) ≤ (cylPoint σ x').1 := by simp only [cylPoint]; linarith
  have he := (hb₁ t ht ht1 _ _ hu hu').1
  have ho := (hb₂ t ht ht1 _ _ hu hu').1
  have hsq : ((cylPoint σ x).1 - (cylPoint σ x').1) ^ 2 = ((σ x).2 - (σ x').2) ^ 2 := by
    simp only [cylPoint]; ring
  rw [hsq] at he ho
  have h1t : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hG := (Real.exp_pos (-((σ x).2 - (σ x').2) ^ 2 / (4 * t))).le
  have hp1 : (1 / t) ^ N₁ ≤ (1 / t) ^ (N₁ + N₂) := pow_le_pow_right₀ h1t (by omega)
  have hp2 : (1 / t) ^ N₂ ≤ (1 / t) ^ (N₁ + N₂) := pow_le_pow_right₀ h1t (by omega)
  have hblock : ‖cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x')‖ ≤
      (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) * Real.exp (-((σ x).2 - (σ x').2) ^ 2 / (4 * t)) := by
    refine (ContinuousLinearMap.norm_prodMap_le' _ _).trans ?_
    have e1 : K₁ * (1 / t) ^ N₁ ≤ K₁ * (1 / t) ^ (N₁ + N₂) := mul_le_mul_of_nonneg_left hp1 hK₁
    have e2 : K₂ * (1 / t) ^ N₂ ≤ K₂ * (1 / t) ^ (N₁ + N₂) := mul_le_mul_of_nonneg_left hp2 hK₂
    nlinarith [mul_le_mul_of_nonneg_right e1 hG, mul_le_mul_of_nonneg_right e2 hG]
  unfold cylKernel4
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h2 := ContinuousLinearMap.opNorm_comp_le (cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x'))
    ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x')))
  calc ‖embPlus WY WM h oY σ x‖ * ‖(cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x')).comp
        ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x')))‖
      ≤ ‖embPlus WY WM h oY σ x‖ * (‖cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x')‖ *
        ‖(extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖embPlus WY WM h oY σ x‖ * (((K₁ + K₂) * (1 / t) ^ (N₁ + N₂) *
          Real.exp (-((σ x).2 - (σ x').2) ^ 2 / (4 * t))) *
        ‖(extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))‖) := by gcongr
    _ = _ := by ring

end TransportedKernel

end Collar

end IndexTheory
