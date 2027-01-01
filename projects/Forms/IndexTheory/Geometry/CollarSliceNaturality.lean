import IndexTheory.Geometry.WhitneyNeckRestriction
import IndexTheory.Geometry.CollarAPSBoundaryLimit

/-! # Whitney extraction under compatible collar maps -/
noncomputable section
open Set Filter Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data E M)
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {N : Type*} [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
  (φ : N → M) (hφ : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, E) ∞ φ)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)
  (d : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, EN) (Y × ℝ) N ∞)

include hφ in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A collar lifted through a smooth map has the same tangential covectors as the actual
ambient Whitney extraction, with the covector itself tied by physical restriction. -/
theorem slice_collarPull_eq_restrict_neckSpace
    {J : Set (Y × ℝ)} (hJ : IsOpen J) (hd : ∀ q ∈ J, φ (d q) = c q)
    (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ d.source)
    {k : ℕ} (α : DifferentialForm 𝓘(ℝ, EN) N k)
    {y : Y} {t : ℝ} (hp : (y,t) ∈ J) (hcsrc : (y,t) ∈ c.source)
    (hdsrc : (y,t) ∈ d.source) (hχ1 : χ (y,t) = 1)
    (β : EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ)
    (hα : α (d (y,t)) = (WM.ρ k (c (y,t)) β).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, E) φ (d (y,t)))) :
    slice t (collarPull d χ hχ α) y =
      WY.ρ k y (β.compContinuousLinearMap (Whitney.neckSpace WY WM c (y,t))) := by
  have he : (fun q => φ (d q)) =ᶠ[𝓝 (y,t)] (fun q => c q) :=
    Filter.eventually_of_mem (hJ.mem_nhds hp) hd
  have hder : (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, E) φ (d (y,t))).comp
      (mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, EN) d (y,t)) =
      mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E) c (y,t) :=
    (mfderiv_comp (y,t) ((hφ (d (y,t))).mdifferentiableAt (by simp))
      (d.mdifferentiableAt (by simp) hdsrc)).symm.trans he.mfderiv_eq
  rw [slice_apply_eq_comp, collarPull_apply_of_mem d χ hχ α hdsrc, hχ1, one_smul]
  calc
    _ = ((WM.ρ k (c (y,t)) β).compContinuousLinearMap
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E) c (y,t))).compContinuousLinearMap
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) := by
      rw [hα]
      apply ContinuousAlternatingMap.ext
      intro v
      change (WM.ρ k (c (y,t)) β) (fun i =>
        mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, E) φ (d (y,t))
          (mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, EN) d (y,t) (v i,0))) =
        (WM.ρ k (c (y,t)) β) (fun i =>
          mfderiv ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E) c (y,t) (v i,0))
      apply congrArg (fun w : Fin k → E => (WM.ρ k (c (y,t)) β) w)
      funext i
      exact congrArg (fun L => L (v i,0)) hder
    _ = _ := (Whitney.restrict_neckSpace WY WM c c.open_source c.contMDiffOn hcsrc β).symm

end IndexTheory.Collar
end

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data E M)
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {N : Type*} [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
  (φ : N → M) (hφ : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, E) ∞ φ)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)
  (d : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, EN) (Y × ℝ) N ∞)
  (h : SmoothRiemannianMetric (𝓡 3) Y)
local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3
local notation "FormsN" => DifferentialForm 𝓘(ℝ, EN) N 0 × DifferentialForm 𝓘(ℝ, EN) N 1 ×
  DifferentialForm 𝓘(ℝ, EN) N 2 × DifferentialForm 𝓘(ℝ, EN) N 3 × DifferentialForm 𝓘(ℝ, EN) N 4
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

include hφ in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Compatible collar lifts preserve the full boundary mode pairing of reconstructed forms. -/
theorem whitneySliceMode_eq_pair4_of_lift
    {J : Set (Y × ℝ)} (hJ : IsOpen J) (hd : ∀ q ∈ J, φ (d q) = c q)
    (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ d.source)
    (ξ : FormsY) (u : M → Whitney.FormFibre4 WM.n) (Φ : FormsN) (t : ℝ)
    (hp : ∀ y, (y,t) ∈ J) (hcsrc : ∀ y, (y,t) ∈ c.source)
    (hdsrc : ∀ y, (y,t) ∈ d.source) (hχ1 : ∀ y, χ (y,t) = 1)
    (hΦ : ∀ y, let L := mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, E) φ (d (y,t))
      Φ.1 (d (y,t)) = (WM.ρ 0 (c (y,t)) (Whitney.FormFibre4.pr₀ (u (c (y,t))))).compContinuousLinearMap L ∧
      Φ.2.1 (d (y,t)) = (WM.ρ 1 (c (y,t)) (Whitney.FormFibre4.pr₁ (u (c (y,t))))).compContinuousLinearMap L ∧
      Φ.2.2.1 (d (y,t)) = (WM.ρ 2 (c (y,t)) (Whitney.FormFibre4.pr₂ (u (c (y,t))))).compContinuousLinearMap L ∧
      Φ.2.2.2.1 (d (y,t)) = (WM.ρ 3 (c (y,t)) (Whitney.FormFibre4.pr₃ (u (c (y,t))))).compContinuousLinearMap L) :
    whitneySliceMode WY WM h c ξ u t = pair4 h (slices4 t (collarPullT d χ hχ Φ)) ξ := by
  have he0 (y : Y) := slice_collarPull_eq_restrict_neckSpace WY WM φ hφ c d hJ hd χ hχ
    Φ.1 (hp y) (hcsrc y) (hdsrc y) (hχ1 y) _ (hΦ y).1
  have he1 (y : Y) := slice_collarPull_eq_restrict_neckSpace WY WM φ hφ c d hJ hd χ hχ
    Φ.2.1 (hp y) (hcsrc y) (hdsrc y) (hχ1 y) _ (hΦ y).2.1
  have he2 (y : Y) := slice_collarPull_eq_restrict_neckSpace WY WM φ hφ c d hJ hd χ hχ
    Φ.2.2.1 (hp y) (hcsrc y) (hdsrc y) (hχ1 y) _ (hΦ y).2.2.1
  have he3 (y : Y) := slice_collarPull_eq_restrict_neckSpace WY WM φ hφ c d hJ hd χ hχ
    Φ.2.2.2.1 (hp y) (hcsrc y) (hdsrc y) (hχ1 y) _ (hΦ y).2.2.2
  rw [whitneySliceMode, pair4_comm]
  change (∫ y, (metricExteriorInnerAt h y (ξ.1 y)
      (WY.ρ 0 y ((Whitney.FormFibre4.pr₀ (u (c (y,t)))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y,t)))) +
    metricExteriorInnerAt h y (ξ.2.2.1 y)
      (WY.ρ 2 y ((Whitney.FormFibre4.pr₂ (u (c (y,t)))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y,t))))) +
    (metricExteriorInnerAt h y (ξ.2.1 y)
      (WY.ρ 1 y ((Whitney.FormFibre4.pr₁ (u (c (y,t)))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y,t)))) +
    metricExteriorInnerAt h y (ξ.2.2.2 y)
      (WY.ρ 3 y (-((Whitney.FormFibre4.pr₃ (u (c (y,t)))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y,t))))))
      ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) = _
  simp_rw [← he0,← he1,← he2, map_neg,← he3]
  have hn (y : Y) : (-slice t (collarPull d χ hχ Φ.2.2.2.1) : DifferentialForm (𝓡 3) Y 3) y =
      -(slice t (collarPull d χ hχ Φ.2.2.2.1) y) := by
    rw [DifferentialForm.neg_apply]
    exact neg_one_smul ℝ (slice t (collarPull d χ hχ Φ.2.2.2.1) y :
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ)
  have hneg : (fun y => metricExteriorInnerAt h y (ξ.2.2.2 y)
      (-(slice t (collarPull d χ hχ Φ.2.2.2.1) y) :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ)) =
      (fun y => metricExteriorInnerAt h y (ξ.2.2.2 y)
        ((-slice t (collarPull d χ hχ Φ.2.2.2.1) : DifferentialForm (𝓡 3) Y 3) y)) := by
    funext y
    exact congrArg (metricExteriorInnerAt h y (ξ.2.2.2 y)) (hn y).symm
  change (∫ y, (_ + _) + (_ +
    (fun y => metricExteriorInnerAt h y (ξ.2.2.2 y)
      (-(slice t (collarPull d χ hχ Φ.2.2.2.1) y) :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ)) y) ∂_) = _
  rw [hneg]
  have h0 := integrable_metricExteriorInnerAt h ξ.1 (slice t (collarPull d χ hχ Φ.1))
  have h1 := integrable_metricExteriorInnerAt h ξ.2.1 (slice t (collarPull d χ hχ Φ.2.1))
  have h2 := integrable_metricExteriorInnerAt h ξ.2.2.1 (slice t (collarPull d χ hχ Φ.2.2.1))
  have h3 := integrable_metricExteriorInnerAt h ξ.2.2.2 (-slice t (collarPull d χ hχ Φ.2.2.2.1))
  erw [integral_add (h0.add h2) (h1.add h3), integral_add h0 h2, integral_add h1 h3]
  change _ = metricFormL2Inner h ξ.1 (slice t (collarPull d χ hχ Φ.1)) +
    metricFormL2Inner h ξ.2.1 (slice t (collarPull d χ hχ Φ.2.1)) +
    metricFormL2Inner h ξ.2.2.1 (slice t (collarPull d χ hχ Φ.2.2.1)) +
    metricFormL2Inner h ξ.2.2.2 (-slice t (collarPull d χ hχ Φ.2.2.2.1))
  unfold metricFormL2Inner
  ring

end IndexTheory.Collar
end
