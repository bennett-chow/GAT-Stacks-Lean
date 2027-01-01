import IndexTheory.Geometry.CollarColumnStrong
import IndexTheory.Geometry.CollarCylinderH4Minus

/-!
Recovered from QSP’s existing `work/della/claude1015/OM` proofs.

# The strong heat equation for the `Ω⁻` collar columns

The `Ω⁻` copy of the weak-to-strong step of `CollarColumnStrong`, for the column `Ψ K̃⁻_τ b` of the
`Ω⁻` cylinder kernel. Everything else in `CollarColumnStrong` (Green's formula on `K`, the bump
argument, `formVec4_strong_of_weak`) is generic in the boundary orientation and is used at `−o_Y`.
-/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section ColumnWeakStrongMinus

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

/-- **From the weak heat identity to an integral identity for smooth `Ω⁻` columns.** The `Ω⁻` copy
of `setIntegral_column_strong`: the neck is isometric oriented for `−o_Y`, `F_τ` is the Whitney
column `Ψ K̃⁻_τ b` on `K` (`0 < τ < 1`), `Φ_t` a pushed collar tuple with Whitney value `Ψ K̃⁻_t b`
and `Φ_C` one with Whitney value the commutator column. If `d/dτ ∫_K ⟪F_τ, φ⟫ = ∫_K ⟪push Φ_T, φ⟫`,
then for every `Ω⁺(o)` test `φ` vanishing near `∂K`:
`∫_K ⟪push Φ_T, φ⟫ = −∫_K ⟪D²(push Φ_t), φ⟫ − ∫_K ⟪push Φ_C, φ⟫`. (A test vanishing near `s = 0`
meets the adjoint mode-wise conditions trivially.) -/
theorem setIntegral_column_strongMinus (hc : IsometricNeckOn c h oY.opposite g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1) {R ε : ℝ} (hR : 0 < R)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    {φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hφ : φ ∈ (signatureComplex4 g o).plus) {δ : ℝ}
    (hδ : 0 < δ) (hφ0 : TupleVanishesOn (collarPullT c χ hχ φ) {p | -δ < p.2})
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (b : Whitney.FormFibre4 WM.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (F : ℝ → M → Whitney.FormFibre4 WM.n)
    (hF : ∀ τ ∈ Ioo 0 1, ∀ x ∈ K, F τ x = neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm τ x x' b)
    (Φt ΦT ΦC : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4)
    (hΦt0 : TupleVanishesOn Φt {p | p.2 < -R / 2 ∨ ε < p.2})
    (hΦt : ∀ x ∈ K, formVec4 WM (neckPushT c Φt) x =
      neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm t x x' b)
    (hΦC : ∀ x ∈ K, formVec4 WM (neckPushT c ΦC) x =
      neckWeight c (deriv (deriv ψ)) x • cylKernel4Minus WY WM h oY c c.symm t x x' b +
        neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4MinusDu WY WM h oY c c.symm t x x' b)
    (hT : HasDerivAt (fun τ => ∫ x in K, fibrePair4 WM g φ x (F τ x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g)
      (∫ x in K, fibrePair4 WM g φ x (formVec4 WM (neckPushT c ΦT) x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) t) :
    ∫ x in K, tupleInnerAt g x (neckPushT c ΦT) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
      -(∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac
          ((signatureComplex4 g o).dirac (neckPushT c Φt))) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) -
        ∫ x in K, tupleInnerAt g x (neckPushT c ΦC) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h oY.opposite)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  set G := collarPullT c χ hχ φ
  have hO' : IsOpen {p : Y × ℝ | -δ < p.2} := isOpen_lt continuous_const continuous_snd
  have hG0 : TupleVanishesOn G {p | p.2 = 0} := fun p hp => hφ0 p (by
    simp only [mem_ofPred_eq] at hp ⊢; rw [hp]; linarith)
  have hDG0' := hφ0.dirac (productMetric h) (timeFirstOrientation h oY.opposite) hO'
  have hDG0 : TupleVanishesOn (C.dirac G) {p | p.2 = 0} := fun p hp => hDG0' p (by
    simp only [mem_ofPred_eq] at hp ⊢; rw [hp]; linarith)
  have hAPS : ∀ ξ lam, IsBEigen h oY ξ lam →
      (0 ≤ lam → pair4 h ξ (normals4 0 (C.dirac G)) = 0) ∧
      (lam < 0 → pair4 h (slices4 0 G) ξ = 0) := fun ξ lam _ =>
    ⟨fun _ => by
      rw [(slices4_normals4_eq_zero_of_vanishes hDG0).2]
      simp [pair4, metricFormL2Inner_zero_right],
     fun _ => by
      rw [(slices4_normals4_eq_zero_of_vanishes hG0).1]
      simp [pair4, metricFormL2Inner_zero_left]⟩
  have hK6 := hasDerivAt_setIntegral_cylColumnMinus WY WM hc hχV W hWV hWs hU hUS hχU hR hAU hAW hwS
    hwV hK hAK hKs hψ hψ0 hψε hψ1 hφ hAPS hu' hx' b ht ht1
  have heq : (fun τ => ∫ x in K, fibrePair4 WM g φ x (F τ x)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) =ᶠ[𝓝 t]
      (fun τ => ∫ x in K, fibrePair4 WM g φ x
        (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm τ x x' b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) := by
    filter_upwards [Ioo_mem_nhds ht ht1] with τ hτ
    exact setIntegral_congr_fun hKm fun x hx => by rw [hF τ hτ x hx]
  have hVK := (hK6.congr_of_eventuallyEq heq).unique hT
  have hint : ∀ Φ ψ' : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4, IntegrableOn (fun x => tupleInnerAt g x Φ ψ') K
        (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) := fun Φ ψ' =>
    (continuous_tupleInnerAt_of_smooth Φ ψ').continuousOn.integrableOn_compact hK
  have hgreen := setIntegral_green_neckPushT (hχ := hχ) hc hχV W hWV hWs hU hUS hχU hR hAU hAW hwS
    hwV hKm hAK hKs hΦt0 φ hδ hφ0
  calc ∫ x in K, tupleInnerAt g x (neckPushT c ΦT) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g
      = ∫ x in K, fibrePair4 WM g φ x (formVec4 WM (neckPushT c ΦT) x)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g :=
        setIntegral_congr_fun hKm fun x _ => (fibrePair4_formVec4 WM g _ _ x).symm
    _ = ∫ x in K, (-fibrePair4 WM g ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)) x
          (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm t x x' b) -
        fibrePair4 WM g φ x (neckWeight c (deriv (deriv ψ)) x •
            cylKernel4Minus WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4MinusDu WY WM h oY c c.symm t x x' b))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g := hVK.symm
    _ = ∫ x in K, (-tupleInnerAt g x (neckPushT c Φt)
          ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)) -
        tupleInnerAt g x (neckPushT c ΦC) φ)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g :=
        setIntegral_congr_fun hKm fun x hx => by
          rw [← hΦt x hx, ← hΦC x hx, fibrePair4_formVec4, fibrePair4_formVec4]
    _ = _ := by
        rw [integral_sub (f := fun x => -tupleInnerAt g x (neckPushT c Φt)
          ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ))) (hint _ _).neg
          (hint _ _), integral_neg, hgreen]

end ColumnWeakStrongMinus

end Collar

end IndexTheory
