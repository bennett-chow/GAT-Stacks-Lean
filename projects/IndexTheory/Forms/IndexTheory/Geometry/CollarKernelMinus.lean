import IndexTheory.Geometry.CollarCylinderTrace

/-!
Recovered from the existing QSP adjoint-collar development in `work/della/claude1015/OM`.

# The carried-over cylinder kernel on `Ω⁻`

`Ω⁻(g, o) = Ω⁺(g, −o)`, and the neck carries the time-first orientation of `−o_Y` to `−o`, so the
`Ω⁻` collar embedding is `Emb⁻ := Emb⁺` for the reversed boundary orientation. The `Ω⁻` (`DD*`)
kernel uses the adjoint cylinder kernels:
`K̃⁻_t(x, x') = Emb⁻_x ∘ (K^{ev,adj}_t ⊕ K^{odd,adj}_t) ∘ Extr_{σ x'}`.
Continuity, the Gaussian bound, and the diagonal trace
`tr K̃⁻_t(x, x) = tr K^{ev,adj}_t + tr K^{odd,adj}_t`.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section MinusKernel
open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)

/-- The collar embedding of `Ω⁻`: `Emb⁺` for the reversed boundary orientation. -/
abbrev embMinus (x : M) :
    Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  embPlus WY WM h oY.opposite σ x

/-- The block-diagonal adjoint (`DD*`) cylinder kernel. -/
def cylBlockAdj (t : ℝ) (q q' : ℝ × Y) :
    Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n →L[ℝ]
      Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n :=
  (apsCylinderKernelAdj WY h oY t q q').prodMap (apsCylinderKernelOddAdj WY h oY t q q')

/-- The block-diagonal `∂_u` of the adjoint cylinder kernel. -/
def cylBlockAdjDu (t : ℝ) (q q' : ℝ × Y) :
    Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n →L[ℝ]
      Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n :=
  (apsCylinderKernelAdjDu WY h oY t q q').prodMap (apsCylinderKernelOddAdjDu WY h oY t q q')

/-- **The transported `Ω⁻` cylinder kernel**
`K̃⁻_t(x, x') = Emb⁻_x ∘ K^{cyl,adj}_t ∘ Extr_{σ x'}`. -/
def cylKernel4Minus (t : ℝ) (x x' : M) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  (embMinus WY WM h oY σ x).comp ((cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x')).comp
    ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))))

/-- Its `∂_u` (in the first collar variable). -/
def cylKernel4MinusDu (t : ℝ) (x x' : M) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  (embMinus WY WM h oY σ x).comp ((cylBlockAdjDu WY h oY t (cylPoint σ x) (cylPoint σ x')).comp
    ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))))

variable {S : Set (Y × ℝ)} (hS : IsOpen S)
  (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {T : Set M} (hT : IsOpen T) (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσS : ∀ z ∈ T, σ z ∈ S)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
private theorem continuousOn_cylPoint_pair :
    ContinuousOn (fun xx : M × M => (cylPoint σ xx.1, cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} := by
  have hσc : ContinuousOn σ T := hσ.continuousOn
  have hcyl : ContinuousOn (cylPoint σ) T := (hσc.snd.neg).prodMk hσc.fst
  exact (hcyl.comp continuousOn_fst fun xx hxx => hxx.1).prodMk
    (hcyl.comp continuousOn_snd fun xx hxx => hxx.2.1)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace M]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
private theorem mapsTo_cylPoint_pair :
    Set.MapsTo (fun xx : M × M => (cylPoint σ xx.1, cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0}
      {pq : (ℝ × Y) × (ℝ × Y) | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} := fun xx hxx => by
  simp only [Set.mem_ofPred_eq, cylPoint]
  exact ⟨by linarith [hxx.2.2.1], by linarith [hxx.2.2.2]⟩

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hσ in
theorem continuousOn_cylBlockAdj {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun xx : M × M => cylBlockAdj WY h oY t (cylPoint σ xx.1) (cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} := by
  have he : ContinuousOn (fun xx : M × M =>
      apsCylinderKernelAdj WY h oY t (cylPoint σ xx.1) (cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} :=
    ((continuousOn_apsCylinderKernel WY h oY ht ht1).2.1.comp
      (continuousOn_cylPoint_pair σ hσ) (mapsTo_cylPoint_pair σ)).congr fun _ _ => rfl
  have ho : ContinuousOn (fun xx : M × M =>
      apsCylinderKernelOddAdj WY h oY t (cylPoint σ xx.1) (cylPoint σ xx.2))
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} :=
    ((continuousOn_apsCylinderKernelOdd WY h oY ht ht1).2.1.comp
      (continuousOn_cylPoint_pair σ hσ) (mapsTo_cylPoint_pair σ)).congr fun _ _ => rfl
  exact (ContinuousLinearMap.prodMapL ℝ (Whitney.Data.EvenFibre WY.n)
    (Whitney.Data.EvenFibre WY.n) (Whitney.Data.OddFibre WY.n)
    (Whitney.Data.OddFibre WY.n)).continuous.comp_continuousOn (he.prodMk ho) |>.congr
      fun _ _ => rfl

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσS in
/-- **Continuity of the `Ω⁻` collar kernel** on collar points, `0 < t ≤ 1`. -/
theorem continuousOn_cylKernel4Minus {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun xx : M × M => cylKernel4Minus WY WM h oY c σ t xx.1 xx.2)
      {xx : M × M | xx.1 ∈ T ∧ xx.2 ∈ T ∧ (σ xx.1).2 ≤ 0 ∧ (σ xx.2).2 ≤ 0} := by
  have hσc : ContinuousOn σ T := hσ.continuousOn
  have hemb := continuousOn_embPlus WY WM h oY.opposite σ hT hσ
  have hext : ContinuousOn (fun x' => (extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))) T :=
    ContinuousOn.clm_prod' ((continuousOn_extrEven WY WM c hS hc).comp hσc hσS)
      ((continuousOn_extrOdd WY WM c hS hc).comp hσc hσS)
  exact (hemb.comp continuousOn_fst fun xx hxx => hxx.1).clm_comp
    ((continuousOn_cylBlockAdj WY h oY σ hσ ht ht1).clm_comp
      (hext.comp continuousOn_snd fun xx hxx => hxx.2.1))

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- **Gaussian bound for the `Ω⁻` collar kernel.** -/
theorem exists_norm_cylKernel4Minus_le :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x x' : M, (σ x).2 ≤ 0 → (σ x').2 ≤ 0 →
      ‖cylKernel4Minus WY WM h oY c σ t x x'‖ ≤ ‖embMinus WY WM h oY σ x‖ *
        ‖(extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))‖ *
          (K * (1 / t) ^ N * Real.exp (-((σ x).2 - (σ x').2) ^ 2 / (4 * t))) := by
  obtain ⟨K₁, N₁, hK₁, hb₁⟩ := exists_norm_apsCylinderKernel_le WY h oY
  obtain ⟨K₂, N₂, hK₂, hb₂⟩ := exists_norm_apsCylinderKernelOdd_le WY h oY
  refine ⟨K₁ + K₂, N₁ + N₂, by positivity, fun t ht ht1 x x' hx hx' => ?_⟩
  have hu : (0 : ℝ) ≤ (cylPoint σ x).1 := by simp only [cylPoint]; linarith
  have hu' : (0 : ℝ) ≤ (cylPoint σ x').1 := by simp only [cylPoint]; linarith
  have he := (hb₁ t ht ht1 _ _ hu hu').2.1
  have ho := (hb₂ t ht ht1 _ _ hu hu').2.1
  have hsq : ((cylPoint σ x).1 - (cylPoint σ x').1) ^ 2 = ((σ x).2 - (σ x').2) ^ 2 := by
    simp only [cylPoint]; ring
  rw [hsq] at he ho
  have h1t : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hG := (Real.exp_pos (-((σ x).2 - (σ x').2) ^ 2 / (4 * t))).le
  have hp1 : (1 / t) ^ N₁ ≤ (1 / t) ^ (N₁ + N₂) := pow_le_pow_right₀ h1t (by omega)
  have hp2 : (1 / t) ^ N₂ ≤ (1 / t) ^ (N₁ + N₂) := pow_le_pow_right₀ h1t (by omega)
  have hblock : ‖cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x')‖ ≤
      (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) * Real.exp (-((σ x).2 - (σ x').2) ^ 2 / (4 * t)) := by
    refine (ContinuousLinearMap.norm_prodMap_le' _ _).trans ?_
    have e1 : K₁ * (1 / t) ^ N₁ ≤ K₁ * (1 / t) ^ (N₁ + N₂) := mul_le_mul_of_nonneg_left hp1 hK₁
    have e2 : K₂ * (1 / t) ^ N₂ ≤ K₂ * (1 / t) ^ (N₁ + N₂) := mul_le_mul_of_nonneg_left hp2 hK₂
    nlinarith [mul_le_mul_of_nonneg_right e1 hG, mul_le_mul_of_nonneg_right e2 hG]
  unfold cylKernel4Minus
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h2 := ContinuousLinearMap.opNorm_comp_le
    (cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x'))
    ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x')))
  calc ‖embMinus WY WM h oY σ x‖ * ‖(cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x')).comp
        ((extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x')))‖
      ≤ ‖embMinus WY WM h oY σ x‖ * (‖cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x')‖ *
        ‖(extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖embMinus WY WM h oY σ x‖ * (((K₁ + K₂) * (1 / t) ^ (N₁ + N₂) *
          Real.exp (-((σ x).2 - (σ x').2) ^ 2 / (4 * t))) *
        ‖(extrEven WY WM c (σ x')).prod (extrOdd WY WM c (σ x'))‖) := by gcongr
    _ = _ := by ring

end MinusKernel

section MinusTrace
open SpectralEta

private local instance tmFinEven (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.EvenFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)))

private local instance tmFinOdd (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.OddFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)))

private local instance tmFinForm (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)
  {S : Set (Y × ℝ)} (hS : IsOpen S) (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {T : Set M} (hT : IsOpen T) (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσc : ∀ p ∈ S, σ (c p) = p) (hcT : ∀ p ∈ S, c p ∈ T)
  {x : M} (hxS : σ x ∈ S) (hcx : c (σ x) = x)

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
/-- `Extr_{σx} ∘ Emb⁻_x` is the slice projection. -/
theorem extr_comp_embMinus :
    ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x))).comp (embMinus WY WM h oY σ x) =
      (WY.evenProj (σ x).1).prodMap (WY.oddProj (σ x).1) :=
  extr_comp_embPlus WY WM h oY.opposite c σ hS hc hT hσ hσc hcT hxS hcx

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
/-- **Diagonal trace of the `Ω⁻` collar kernel**:
`tr K̃⁻_t(x, x) = tr K^{ev,adj}_t(q, q) + tr K^{odd,adj}_t(q, q)`. -/
theorem trace_cylKernel4Minus (t : ℝ) :
    LinearMap.trace ℝ (Whitney.FormFibre4 WM.n)
        (cylKernel4Minus WY WM h oY c σ t x x).toLinearMap =
      LinearMap.trace ℝ (Whitney.Data.EvenFibre WY.n)
          (apsCylinderKernelAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).toLinearMap +
        LinearMap.trace ℝ (Whitney.Data.OddFibre WY.n)
          (apsCylinderKernelOddAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).toLinearMap := by
  have hEE := extr_comp_embMinus WY WM h oY c σ hS hc hT hσ hσc hcT hxS hcx
  have hcomm := LinearMap.trace_comp_comm' (R := ℝ)
    ((cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
      ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))).toLinearMap
    (embMinus WY WM h oY σ x).toLinearMap
  have hK : (cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
      ((WY.evenProj (σ x).1).prodMap (WY.oddProj (σ x).1)) =
      cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x) := by
    have he : (WY.modeKernelSeries h (fun i => apsHeatKernelAdj (evenSigEigenvalue h oY i) t)
        (evenSigForm h oY) (cylPoint σ x) (cylPoint σ x)).comp (WY.evenProj (σ x).1) =
        WY.modeKernelSeries h (fun i => apsHeatKernelAdj (evenSigEigenvalue h oY i) t)
          (evenSigForm h oY) (cylPoint σ x) (cylPoint σ x) :=
      WY.modeKernelSeries_comp_evenProj h
        (fun i => apsHeatKernelAdj (evenSigEigenvalue h oY i) t)
        (evenSigForm h oY) (cylPoint σ x) (cylPoint σ x)
    have ho : (WY.oddModeKernelSeries h (fun i => apsHeatKernelAdj (evenSigEigenvalue h oY i) t)
        (fun i => evenOddStar h oY (evenSigForm h oY i)) (cylPoint σ x) (cylPoint σ x)).comp
          (WY.oddProj (σ x).1) =
        WY.oddModeKernelSeries h (fun i => apsHeatKernelAdj (evenSigEigenvalue h oY i) t)
          (fun i => evenOddStar h oY (evenSigForm h oY i)) (cylPoint σ x) (cylPoint σ x) :=
      WY.oddModeKernelSeries_comp_oddProj h
        (fun i => apsHeatKernelAdj (evenSigEigenvalue h oY i) t)
        (fun i => evenOddStar h oY (evenSigForm h oY i)) (cylPoint σ x) (cylPoint σ x)
    refine ContinuousLinearMap.ext fun e => ?_
    change ((apsCylinderKernelAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
        (WY.evenProj (σ x).1) e.1, (apsCylinderKernelOddAdj WY h oY t (cylPoint σ x)
          (cylPoint σ x)).comp (WY.oddProj (σ x).1) e.2) = _
    unfold apsCylinderKernelAdj apsCylinderKernelOddAdj
    rw [he, ho]
    rfl
  have h1 : (cylKernel4Minus WY WM h oY c σ t x x).toLinearMap =
      (embMinus WY WM h oY σ x).toLinearMap ∘ₗ ((cylBlockAdj WY h oY t (cylPoint σ x)
        (cylPoint σ x)).comp ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))).toLinearMap :=
    rfl
  have h2 : ((cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
      ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))).toLinearMap ∘ₗ
        (embMinus WY WM h oY σ x).toLinearMap =
      (cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).toLinearMap := by
    change (((cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
      ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))).comp
        (embMinus WY WM h oY σ x)).toLinearMap = _
    rw [ContinuousLinearMap.comp_assoc, hEE, hK]
  rw [h1, hcomm, h2]
  exact LinearMap.trace_prodMap' _ _

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
/-- **Trace of `K̃⁻ ∘ Π`** for any fibre endomorphism `Π` fixing the image of `Emb⁻_x`: equal to
the sum of the adjoint traces. With `Π = Π⁻` this is ZET's `hKm`. -/
theorem trace_cylKernel4Minus_comp
    (Pm : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    (hPm : Pm.comp (embMinus WY WM h oY σ x) = embMinus WY WM h oY σ x) (t : ℝ) :
    LinearMap.trace ℝ (Whitney.FormFibre4 WM.n)
        ((cylKernel4Minus WY WM h oY c σ t x x).comp Pm).toLinearMap =
      LinearMap.trace ℝ (Whitney.Data.EvenFibre WY.n)
          (apsCylinderKernelAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).toLinearMap +
        LinearMap.trace ℝ (Whitney.Data.OddFibre WY.n)
          (apsCylinderKernelOddAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).toLinearMap := by
  rw [← trace_cylKernel4Minus WY WM h oY c σ hS hc hT hσ hσc hcT hxS hcx t]
  have h1 : ((cylKernel4Minus WY WM h oY c σ t x x).comp Pm).toLinearMap =
      (embMinus WY WM h oY σ x).toLinearMap ∘ₗ (((cylBlockAdj WY h oY t (cylPoint σ x)
        (cylPoint σ x)).comp ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))).comp
          Pm).toLinearMap := rfl
  have h2 : (cylKernel4Minus WY WM h oY c σ t x x).toLinearMap =
      (embMinus WY WM h oY σ x).toLinearMap ∘ₗ ((cylBlockAdj WY h oY t (cylPoint σ x)
        (cylPoint σ x)).comp ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))).toLinearMap :=
    rfl
  set BE := (cylBlockAdj WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
    ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))
  have hc1 := LinearMap.trace_comp_comm' (R := ℝ) (BE.comp Pm).toLinearMap
    (embMinus WY WM h oY σ x).toLinearMap
  have hc2 := LinearMap.trace_comp_comm' (R := ℝ) BE.toLinearMap
    (embMinus WY WM h oY σ x).toLinearMap
  have h3 : (BE.comp Pm).toLinearMap ∘ₗ (embMinus WY WM h oY σ x).toLinearMap =
      BE.toLinearMap ∘ₗ (embMinus WY WM h oY σ x).toLinearMap := by
    change ((BE.comp Pm).comp (embMinus WY WM h oY σ x)).toLinearMap =
      (BE.comp (embMinus WY WM h oY σ x)).toLinearMap
    rw [ContinuousLinearMap.comp_assoc, hPm]
  rw [h1, h2, hc1, hc2, h3]

end MinusTrace

end Collar

end IndexTheory
