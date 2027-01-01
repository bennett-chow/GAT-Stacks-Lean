import IndexTheory.Geometry.WhitneyFormOperator
import IndexTheory.Geometry.WhitneyFormMetricBound
import IndexTheory.Integration.MetricFormL2Pairing
import IndexTheory.Geometry.SignatureComplex4
import IndexTheory.Geometry.HodgeLaplacianTwoForm
import IndexTheory.Geometry.MetricFormPairing

/-!
# Interior parametrices conjugated by a pointwise isometric form operator

`IsInteriorParametrix g W O m Δ A G R` packages, for a degree-`m` kernel `G` with error `R`: support
in `O`, continuity of the Whitney transfers (P1), `L¹` column bounds in both variables (P2), the
residual bound (P3), the weak initial condition (P4') and the weak heat equation (Hw) for `Δ`.
`Whitney.Data.opFibre S x` is the fibre map of a pointwise form operator `S`. Conjugating a package
by a pointwise isometric linear equivalence `S : Ωᵏ ≃ Ωˡ` intertwining the Laplacians gives a
package in degree `l` (`IsInteriorParametrix.conj`).

In dimension four this defines `Δ₃ = d₂ δ₃ + δ₄ d₃` (`metricHodgeLaplacianThreeForm`) and
`Δ₄ = d₃ δ₄` (`metricHodgeLaplacianFourForm`), proves `Δ₃ ⋆₁ = ⋆₁ Δ₁` and `Δ₄ ⋆₀ = ⋆₀ Δ₀`, and
turns `Δ₁`/`Δ₀` packages into `Δ₃`/`Δ₄` packages (`IsInteriorParametrix.threeForm_of_oneForm`,
`IsInteriorParametrix.fourForm_of_zeroForm`).
-/

noncomputable section

namespace IndexTheory

section InteriorParametrixConj
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance ipcMeasM : MeasurableSpace M := borel M
private local instance ipcBorelM : BorelSpace M := ⟨rfl⟩

/-- The interior-parametrix interface (OSO's A2.4 consumer spec) in degree `m`. -/
def IsInteriorParametrix {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (W : Whitney.Data E M)
    (O : Set (M × M)) (Δ : DifferentialForm 𝓘(ℝ, E) M m →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M m)
    (A : ℝ) (G R : ℝ → M → M → (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) : Prop :=
  0 ≤ A ∧
  (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
  ContinuousOn (fun q : ℝ × M × M => W.transfer m (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
  ContinuousOn (fun q : ℝ × M × M => W.transfer m (R q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
  (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
    ∫ y, ‖W.transfer m (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
  (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
    ∫ x, ‖W.transfer m (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
  (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M, ‖W.transfer m (R s) x y‖ ≤ A * s ^ 2) ∧
  (∀ (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M m),
    Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b))) ∧
  (∀ (y : M) (b : E [⋀^Fin m]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M m) (s : ℝ), 0 < s →
    HasDerivAt (fun r => ∫ x, metricExteriorInnerAt g x (h x) (G r x y b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      ((∫ x, metricExteriorInnerAt g x (h x) (R s x y b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) -
        ∫ x, metricExteriorInnerAt g x ((Δ h) x) (G s x y b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) s)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The fibre map `Λᵏ_x → Λˡ_x` of a pointwise form operator. -/
def Whitney.Data.opFibre (W : Whitney.Data E M) {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l) (x : M) :
    (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin l]→L[ℝ] ℝ) :=
  (W.ρ l x).comp ((W.opCoord S x).comp (W.ι k x))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The fibre map of a pointwise operator evaluates the operator. -/
theorem Whitney.Data.opFibre_apply_form (W : Whitney.Data E M) {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l)
    (hS : ∀ (α α' : DifferentialForm 𝓘(ℝ, E) M k) (y : M), α y = α' y → S α y = S α' y)
    (α : DifferentialForm 𝓘(ℝ, E) M k) (x : M) :
    W.opFibre S x (α x) = S α x := by
  change W.ρ l x (W.opCoord S x (W.formVec k α x)) = _
  rw [W.opCoord_formVec S hS α x]
  exact W.ρ_ι l x (S α x)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The Whitney image of the fibre map is the Whitney-coordinate operator. -/
theorem Whitney.Data.ι_opFibre (W : Whitney.Data E M) {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l) (x : M)
    (v : E [⋀^Fin k]→L[ℝ] ℝ) :
    W.ι l x (W.opFibre S x v) = W.opCoord S x (W.ι k x v) := by
  show W.ι l x (W.ρ l x (W.ι l x (S (W.constForm k (W.ι k x v)) x))) =
    W.ι l x (S (W.constForm k (W.ι k x v)) x)
  exact congrArg (W.ι l x) (W.ρ_ι l x _)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The fibre map after restriction is the restriction of the Whitney-coordinate operator. -/
theorem Whitney.Data.opFibre_ρ (W : Whitney.Data E M) {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l)
    (hS : ∀ (α α' : DifferentialForm 𝓘(ℝ, E) M k) (y : M), α y = α' y → S α y = S α' y)
    (y : M) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :
    W.opFibre S y (W.ρ k y β) = W.ρ l y (W.opCoord S y β) := by
  show W.ρ l y (W.ι l y (S (W.constForm k (W.ι k y (W.ρ k y β))) y)) =
    W.ρ l y (W.ι l y (S (W.constForm k β) y))
  exact congrArg (fun w => W.ρ l y (W.ι l y w))
    (hS _ _ y (by rw [W.constForm_apply, W.constForm_apply, W.ρ_ι]))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- A form with prescribed value at a point. -/
theorem Whitney.Data.constForm_ι_apply (W : Whitney.Data E M) {k : ℕ} (x : M)
    (v : E [⋀^Fin k]→L[ℝ] ℝ) : W.constForm k (W.ι k x v) x = v := by
  rw [W.constForm_apply, W.ρ_ι]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- Transfer of a conjugated kernel. -/
theorem Whitney.Data.transfer_opFibre_conj (W : Whitney.Data E M) {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l)
    (S' : DifferentialForm 𝓘(ℝ, E) M l →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M k)
    (hS' : ∀ (α α' : DifferentialForm 𝓘(ℝ, E) M l) (y : M), α y = α' y → S' α y = S' α' y)
    (K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) (x y : M) :
    W.transfer l (fun x y => (W.opFibre S x).comp ((K x y).comp (W.opFibre S' y))) x y =
      (W.opCoord S x).comp ((W.transfer k K x y).comp (W.opCoord S' y)) := by
  refine ContinuousLinearMap.ext fun β => ?_
  change W.ι l x (W.opFibre S x (K x y (W.opFibre S' y (W.ρ l y β)))) =
    W.opCoord S x (W.ι k x (K x y (W.ρ k y (W.opCoord S' y β))))
  rw [W.ι_opFibre, W.opFibre_ρ S' hS']

omit [T2Space M] [CompactSpace M] in
/-- The fibre map of a pointwise isometric operator is isometric. -/
theorem Whitney.Data.metricExteriorInnerAt_opFibre (W : Whitney.Data E M)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l)
    (hS : ∀ (α α' : DifferentialForm 𝓘(ℝ, E) M k) (y : M), α y = α' y → S α y = S α' y)
    (hiso : ∀ (α β : DifferentialForm 𝓘(ℝ, E) M k) (x : M),
      metricExteriorInnerAt g x (S α x) (S β x) = metricExteriorInnerAt g x (α x) (β x))
    (x : M) (a b : E [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (W.opFibre S x a) (W.opFibre S x b) =
      metricExteriorInnerAt g x a b := by
  have ha := W.opFibre_apply_form S hS (W.constForm k (W.ι k x a)) x
  have hb := W.opFibre_apply_form S hS (W.constForm k (W.ι k x b)) x
  rw [W.constForm_ι_apply] at ha hb
  rw [ha, hb, hiso, W.constForm_ι_apply, W.constForm_ι_apply]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- Fibre maps of mutually inverse pointwise operators are inverse. -/
theorem Whitney.Data.opFibre_opFibre_symm (W : Whitney.Data E M) {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k ≃ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l)
    (hS : ∀ (α α' : DifferentialForm 𝓘(ℝ, E) M k) (y : M), α y = α' y → S α y = S α' y)
    (hS' : ∀ (α α' : DifferentialForm 𝓘(ℝ, E) M l) (y : M), α y = α' y →
      S.symm α y = S.symm α' y)
    (x : M) (v : E [⋀^Fin l]→L[ℝ] ℝ) :
    W.opFibre S.toLinearMap x (W.opFibre S.symm.toLinearMap x v) = v := by
  have h1 := W.opFibre_apply_form S.symm.toLinearMap hS' (W.constForm l (W.ι l x v)) x
  rw [W.constForm_ι_apply] at h1
  rw [h1]
  have h2 := W.opFibre_apply_form S.toLinearMap hS (S.symm (W.constForm l (W.ι l x v))) x
  change W.opFibre S.toLinearMap x (S.symm (W.constForm l (W.ι l x v)) x) = v
  rw [h2]
  change S (S.symm (W.constForm l (W.ι l x v))) x = v
  rw [LinearEquiv.apply_symm_apply, W.constForm_ι_apply]

omit [T2Space M] [CompactSpace M] in
/-- Moving a pointwise isometric operator across the fibre pairing. -/
theorem Whitney.Data.metricExteriorInnerAt_opFibre_right (W : Whitney.Data E M)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k ≃ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l)
    (hS : ∀ (α α' : DifferentialForm 𝓘(ℝ, E) M k) (y : M), α y = α' y → S α y = S α' y)
    (hiso : ∀ (α β : DifferentialForm 𝓘(ℝ, E) M k) (x : M),
      metricExteriorInnerAt g x (S α x) (S β x) = metricExteriorInnerAt g x (α x) (β x))
    (h : DifferentialForm 𝓘(ℝ, E) M l) (x : M) (u : E [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (h x) (W.opFibre S.toLinearMap x u) =
      metricExteriorInnerAt g x (S.symm h x) u := by
  have hh : h x = W.opFibre S.toLinearMap x (S.symm h x) := by
    rw [W.opFibre_apply_form S.toLinearMap hS]
    change h x = S (S.symm h) x
    rw [LinearEquiv.apply_symm_apply]
  rw [hh]
  exact W.metricExteriorInnerAt_opFibre g S.toLinearMap hS hiso x _ u

/-- **Conjugating an interior parametrix by a pointwise isometry.** If `S : Ωᵏ ≃ Ωˡ` and its
inverse act pointwise, `S` is isometric for the exterior fibre metrics and intertwines the
Laplacians (`Δₗ ∘ S = S ∘ Δₖ`), then a degree-`k` package `(A, G, R)` gives the degree-`l` package
`G' s x y = S_x ∘ G s x y ∘ S⁻¹_y` (with `R'` likewise). -/
theorem IsInteriorParametrix.conj {k l : ℕ} {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {W : Whitney.Data E M} {O : Set (M × M)}
    {Δk : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M k}
    {Δl : DifferentialForm 𝓘(ℝ, E) M l →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l}
    {A : ℝ} {G R : ℝ → M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)}
    (hP : IsInteriorParametrix g W O Δk A G R)
    (S : DifferentialForm 𝓘(ℝ, E) M k ≃ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l)
    (hS : ∀ (α α' : DifferentialForm 𝓘(ℝ, E) M k) (y : M), α y = α' y → S α y = S α' y)
    (hS' : ∀ (α α' : DifferentialForm 𝓘(ℝ, E) M l) (y : M), α y = α' y →
      S.symm α y = S.symm α' y)
    (hiso : ∀ (α β : DifferentialForm 𝓘(ℝ, E) M k) (x : M),
      metricExteriorInnerAt g x (S α x) (S β x) = metricExteriorInnerAt g x (α x) (β x))
    (hcomm : ∀ α : DifferentialForm 𝓘(ℝ, E) M k, Δl (S α) = S (Δk α)) :
    ∃ A' : ℝ, IsInteriorParametrix g W O Δl A'
      (fun s x y => (W.opFibre S.toLinearMap x).comp ((G s x y).comp
        (W.opFibre S.symm.toLinearMap y)))
      (fun s x y => (W.opFibre S.toLinearMap x).comp ((R s x y).comp
        (W.opFibre S.symm.toLinearMap y))) := by
  classical
  obtain ⟨hA, hSupp, hP1G, hP1R, hP2, hP2x, hP3, hP4, hHw⟩ := hP
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  -- bounds of the Whitney-coordinate operators
  obtain ⟨B₀, hB₀⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin l]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord S.toLinearMap).continuousOn
  obtain ⟨B₁, hB₁⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord S.symm.toLinearMap).continuousOn
  let B := max B₀ 0
  let B' := max B₁ 0
  have hB : ∀ x, ‖W.opCoord S.toLinearMap x‖ ≤ B := fun x => (hB₀ x (mem_univ x)).trans (le_max_left _ _)
  have hB' : ∀ x, ‖W.opCoord S.symm.toLinearMap x‖ ≤ B' :=
    fun x => (hB₁ x (mem_univ x)).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB0' : 0 ≤ B' := le_max_right _ _
  have htr : ∀ (K : ℝ → M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) s x y,
      W.transfer l (fun x y => (W.opFibre S.toLinearMap x).comp ((K s x y).comp
        (W.opFibre S.symm.toLinearMap y))) x y =
      (W.opCoord S.toLinearMap x).comp ((W.transfer k (K s) x y).comp
        (W.opCoord S.symm.toLinearMap y)) := fun K s x y =>
    W.transfer_opFibre_conj S.toLinearMap S.symm.toLinearMap hS' (K s) x y
  have hnorm : ∀ (K : ℝ → M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) s x y,
      ‖W.transfer l (fun x y => (W.opFibre S.toLinearMap x).comp ((K s x y).comp
        (W.opFibre S.symm.toLinearMap y))) x y‖ ≤ B * B' * ‖W.transfer k (K s) x y‖ := by
    intro K s x y
    rw [htr]
    calc _ ≤ ‖W.opCoord S.toLinearMap x‖ * (‖W.transfer k (K s) x y‖ *
          ‖W.opCoord S.symm.toLinearMap y‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ B * (‖W.transfer k (K s) x y‖ * B') :=
          mul_le_mul (hB x) (mul_le_mul_of_nonneg_left (hB' y) (by positivity))
            (by positivity) hB0
      _ = B * B' * ‖W.transfer k (K s) x y‖ := by ring
  have hcontK : ∀ (K : ℝ → M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)),
      ContinuousOn (fun q : ℝ × M × M => W.transfer k (K q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun q : ℝ × M × M => W.transfer l (fun x y =>
        (W.opFibre S.toLinearMap x).comp ((K q.1 x y).comp
          (W.opFibre S.symm.toLinearMap y))) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
    intro K hK
    have h1 : Continuous (fun q : ℝ × M × M => W.opCoord S.toLinearMap q.2.1) :=
      (W.continuous_opCoord S.toLinearMap).comp (continuous_fst.comp continuous_snd)
    have h2 : Continuous (fun q : ℝ × M × M => W.opCoord S.symm.toLinearMap q.2.2) :=
      (W.continuous_opCoord S.symm.toLinearMap).comp (continuous_snd.comp continuous_snd)
    refine (h1.continuousOn.clm_comp (hK.clm_comp h2.continuousOn)).congr (fun q _ => ?_)
    exact htr K q.1 q.2.1 q.2.2
  -- pairing identity
  have hpair : ∀ (h : DifferentialForm 𝓘(ℝ, E) M l) (x : M) (u : E [⋀^Fin k]→L[ℝ] ℝ),
      metricExteriorInnerAt g x (h x) (W.opFibre S.toLinearMap x u) =
        metricExteriorInnerAt g x (S.symm h x) u :=
    fun h x u => W.metricExteriorInnerAt_opFibre_right g S hS hiso h x u
  refine ⟨B * B' * A, ?_⟩
  refine ⟨by positivity, ?_, hcontK G hP1G, hcontK R hP1R, ?_, ?_, ?_, ?_, ?_⟩
  · intro s x y hxy
    obtain ⟨hG0, hR0⟩ := hSupp s x y hxy
    constructor
    · show (W.opFibre S.toLinearMap x).comp ((G s x y).comp _) = 0
      rw [hG0]; simp
    · show (W.opFibre S.toLinearMap x).comp ((R s x y).comp _) = 0
      rw [hR0]; simp
  · intro s hs x
    have hc : Continuous (fun y => ‖W.transfer k (G s) x y‖) := by
      have hc0 : Continuous (fun y => W.transfer k (G s) x y) :=
        hP1G.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          (fun y => ⟨hs.1, mem_univ _⟩)
      exact Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ)) hc0
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall (fun y => by
        simp only [Pi.zero_apply]; positivity))
      ((hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul (B * B'))
      (Eventually.of_forall (fun y => hnorm G s x y))) ?_
    rw [integral_const_mul]
    calc B * B' * ∫ y, ‖W.transfer k (G s) x y‖
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
      _ ≤ B * B' * A := mul_le_mul_of_nonneg_left (hP2 s hs x) (by positivity)
  · intro s hs y
    have hc : Continuous (fun x => ‖W.transfer k (G s) x y‖) := by
      have hc0 : Continuous (fun x => W.transfer k (G s) x y) :=
        hP1G.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const))
          (fun x => ⟨hs.1, mem_univ _⟩)
      exact Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ)) hc0
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall (fun x => by
        simp only [Pi.zero_apply]; positivity))
      ((hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul (B * B'))
      (Eventually.of_forall (fun x => hnorm G s x y))) ?_
    rw [integral_const_mul]
    calc B * B' * ∫ x, ‖W.transfer k (G s) x y‖
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
      _ ≤ B * B' * A := mul_le_mul_of_nonneg_left (hP2x s hs y) (by positivity)
  · intro s hs x y
    calc _ ≤ B * B' * ‖W.transfer k (R s) x y‖ := hnorm R s x y
      _ ≤ B * B' * (A * s ^ 2) := mul_le_mul_of_nonneg_left (hP3 s hs x y) (by positivity)
      _ = B * B' * A * s ^ 2 := by ring
  · intro y b h
    have hlim := hP4 y (W.opFibre S.symm.toLinearMap y b) (S.symm h)
    have hval : metricExteriorInnerAt g y (S.symm h y) (W.opFibre S.symm.toLinearMap y b) =
        metricExteriorInnerAt g y (h y) b := by
      rw [← hpair h y, W.opFibre_opFibre_symm S hS hS' y b]
    rw [hval] at hlim
    refine hlim.congr (fun s => integral_congr_ae (ae_of_all _ fun x => ?_))
    exact (hpair h x _).symm
  · intro y b h s hs
    have hd := hHw y (W.opFibre S.symm.toLinearMap y b) (S.symm h) s hs
    have hΔ : S.symm (Δl h) = Δk (S.symm h) := by
      have := hcomm (S.symm h)
      rw [LinearEquiv.apply_symm_apply] at this
      rw [this, LinearEquiv.symm_apply_apply]
    have e1 : (∫ x, metricExteriorInnerAt g x (h x) ((W.opFibre S.toLinearMap x).comp
        ((R s x y).comp (W.opFibre S.symm.toLinearMap y)) b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) =
        ∫ x, metricExteriorInnerAt g x (S.symm h x) (R s x y (W.opFibre S.symm.toLinearMap y b))
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g :=
      integral_congr_ae (ae_of_all _ fun x => hpair h x _)
    have e2 : (∫ x, metricExteriorInnerAt g x ((Δl h) x) ((W.opFibre S.toLinearMap x).comp
        ((G s x y).comp (W.opFibre S.symm.toLinearMap y)) b)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) =
        ∫ x, metricExteriorInnerAt g x ((Δk (S.symm h)) x)
          (G s x y (W.opFibre S.symm.toLinearMap y b))
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [← hΔ]
      exact hpair (Δl h) x _
    rw [e1, e2]
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    exact integral_congr_ae (ae_of_all _ fun x => hpair h x _)

end InteriorParametrixConj

section HodgeLaplacianThreeFour
open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The Hodge Laplacian on three-forms in dimension four, `Δ₃ = d₂ δ₃ + δ₄ d₃`. -/
def metricHodgeLaplacianThreeForm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) :
    DifferentialForm 𝓘(ℝ, E) M 3 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 3 :=
  (exteriorDerivativeLinearMap (IM := 𝓘(ℝ, E)) (M := M) 2).comp (metricCodifferentialThreeForm g o) +
    (metricCodifferentialFourForm g o).comp (exteriorDerivativeLinearMap (IM := 𝓘(ℝ, E)) (M := M) 3)

/-- The Hodge Laplacian on four-forms in dimension four, `Δ₄ = d₃ δ₄`. -/
def metricHodgeLaplacianFourForm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) :
    DifferentialForm 𝓘(ℝ, E) M 4 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 4 :=
  (exteriorDerivativeLinearMap (IM := 𝓘(ℝ, E)) (M := M) 3).comp (metricCodifferentialFourForm g o)

/-- `Δ₃ ⋆₁ = ⋆₁ Δ₁`. -/
theorem metricHodgeLaplacianThreeForm_hodgeStarOneForm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (α : DifferentialForm 𝓘(ℝ, E) M 1) :
    metricHodgeLaplacianThreeForm g o (metricHodgeStarOneForm g o α) =
      metricHodgeStarOneForm g o (metricHodgeLaplacianOneForm g o α) := by
  simp only [metricHodgeLaplacianThreeForm, metricHodgeLaplacianOneForm, metricCodifferentialThreeForm,
    metricCodifferentialFourForm, metricCodifferentialOneForm, metricCodifferentialTwoForm,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_coe,
    map_add, map_neg, metricHodgeStarThreeForm_oneForm, metricHodgeStarOneForm_threeForm, neg_neg]
  abel

/-- `Δ₄ ⋆₀ = ⋆₀ Δ₀`. -/
theorem metricHodgeLaplacianFourForm_hodgeStarZeroForm4 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (f : DifferentialForm 𝓘(ℝ, E) M 0) :
    metricHodgeLaplacianFourForm g o (metricHodgeStarZeroForm4 g o f) =
      metricHodgeStarZeroForm4 g o (metricHodgeLaplacianZeroForm g o f) := by
  simp only [metricHodgeLaplacianFourForm, metricHodgeLaplacianZeroForm, metricCodifferentialFourForm,
    metricCodifferentialOneForm, LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_coe,
    map_neg, metricHodgeStarFourForm_zeroForm4, metricHodgeStarZeroForm4_fourForm]

/-- `⋆₁` acts pointwise. -/
theorem metricHodgeStarOneForm_pointwise (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (α α' : DifferentialForm 𝓘(ℝ, E) M 1) (y : M)
    (h : α y = α' y) : metricHodgeStarOneForm g o α y = metricHodgeStarOneForm g o α' y := by
  rw [metricHodgeStarOneForm_apply, metricHodgeStarOneForm_apply, h]

/-- `⋆₃` acts pointwise. -/
theorem metricHodgeStarThreeForm_pointwise (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (α α' : DifferentialForm 𝓘(ℝ, E) M 3) (y : M)
    (h : α y = α' y) : metricHodgeStarThreeForm g o α y = metricHodgeStarThreeForm g o α' y := by
  rw [metricHodgeStarThreeForm_apply, metricHodgeStarThreeForm_apply, h]

/-- `⋆₀` acts pointwise. -/
theorem metricHodgeStarZeroForm4_pointwise (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (f f' : DifferentialForm 𝓘(ℝ, E) M 0) (y : M)
    (h : f y = f' y) : metricHodgeStarZeroForm4 g o f y = metricHodgeStarZeroForm4 g o f' y := by
  rw [metricHodgeStarZeroForm4_apply, metricHodgeStarZeroForm4_apply, h]

/-- `⋆₄` acts pointwise. -/
theorem metricHodgeStarFourForm_pointwise (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (w w' : DifferentialForm 𝓘(ℝ, E) M 4) (y : M)
    (h : w y = w' y) : metricHodgeStarFourForm g o w y = metricHodgeStarFourForm g o w' y := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [metricHodgeStarFourForm_apply_apply, metricHodgeStarFourForm_apply_apply]
  exact topFormDensity_eq_of_eq_smul g o w y _ (h.trans (eq_topFormDensity_smul g o w' y))

end HodgeLaplacianThreeFour

section InteriorParametrixStar
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance ipsMeasM : MeasurableSpace M := borel M
private local instance ipsBorelM : BorelSpace M := ⟨rfl⟩

/-- **Degree three from degree one.** Conjugating a `Δ₁` interior parametrix by the Hodge star,
`G³ s x y = ⋆₁ ∘ G s x y ∘ ⋆₁⁻¹`, gives a `Δ₃` interior parametrix. -/
theorem IsInteriorParametrix.threeForm_of_oneForm {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) {W : Whitney.Data E M} {O : Set (M × M)} {A : ℝ}
    {G R : ℝ → M → M → (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ)}
    (hP : IsInteriorParametrix g W O (metricHodgeLaplacianOneForm g o) A G R) :
    ∃ A' : ℝ, IsInteriorParametrix g W O (metricHodgeLaplacianThreeForm g o) A'
      (fun s x y => (W.opFibre (metricHodgeStarOneForm g o).toLinearMap x).comp ((G s x y).comp
        (W.opFibre (metricHodgeStarOneForm g o).symm.toLinearMap y)))
      (fun s x y => (W.opFibre (metricHodgeStarOneForm g o).toLinearMap x).comp ((R s x y).comp
        (W.opFibre (metricHodgeStarOneForm g o).symm.toLinearMap y))) :=
  hP.conj (metricHodgeStarOneForm g o) (metricHodgeStarOneForm_pointwise g o)
    (fun α α' y hy => by
      simp only [metricHodgeStarOneForm_symm_apply]
      rw [DifferentialForm.neg_apply, DifferentialForm.neg_apply,
        metricHodgeStarThreeForm_pointwise g o α α' y hy])
    (metricExteriorInnerAt_hodgeStarOneForm g o)
    (metricHodgeLaplacianThreeForm_hodgeStarOneForm g o)

/-- **Degree four from degree zero.** Conjugating a `Δ₀` interior parametrix by the Hodge star,
`G⁴ s x y = ⋆₀ ∘ G s x y ∘ ⋆₄`, gives a `Δ₄` interior parametrix. -/
theorem IsInteriorParametrix.fourForm_of_zeroForm {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) {W : Whitney.Data E M} {O : Set (M × M)} {A : ℝ}
    {G R : ℝ → M → M → (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ)}
    (hP : IsInteriorParametrix g W O (metricHodgeLaplacianZeroForm g o) A G R) :
    ∃ A' : ℝ, IsInteriorParametrix g W O (metricHodgeLaplacianFourForm g o) A'
      (fun s x y => (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        ((G s x y).comp (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)))
      (fun s x y => (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        ((R s x y).comp (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y))) :=
  hP.conj (metricHodgeStarZeroFormEquiv4 g o) (metricHodgeStarZeroForm4_pointwise g o)
    (metricHodgeStarFourForm_pointwise g o)
    (metricExteriorInnerAt_hodgeStarZeroForm4 g o)
    (metricHodgeLaplacianFourForm_hodgeStarZeroForm4 g o)

end InteriorParametrixStar

end IndexTheory
