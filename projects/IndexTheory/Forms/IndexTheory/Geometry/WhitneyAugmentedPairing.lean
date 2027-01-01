import IndexTheory.Geometry.CollarModeColumn
import IndexTheory.Geometry.WhitneyFormOperator
import IndexTheory.Analysis.FibreTransport

/-!
# The augmented Whitney pairing

The fibre metric on Whitney coordinates augmented by the coordinate inner product on the kernel of
the Whitney projection: it is positive definite, and against values of actual forms it is the
metric pairing.
-/
noncomputable section
open Set Manifold DifferentialGeometry Filter
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section AugmentedPairing

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WM : Whitney.Data EM M) (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M)

private local instance aug_finDimAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite

private local instance aug_finDimFibre (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

set_option maxSynthPendingDepth 3 in
/-- The coordinate inner product on `Λᵏ (ℝⁿ)*`: `⟨α, β⟩ = Σ_f α(e_f) β(e_f)` over all `k`-tuples of
standard basis vectors. -/
def coordInner (n k : ℕ) :
    (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ f : Fin k → Fin n, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      fun i => EuclideanSpace.single (f i) 1)
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      fun i => EuclideanSpace.single (f i) 1)

theorem coordInner_apply (n k : ℕ) (α β : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    coordInner n k α β = ∑ f : Fin k → Fin n,
      α (fun i => EuclideanSpace.single (f i) 1) * β (fun i => EuclideanSpace.single (f i) 1) := by
  simp [coordInner]

theorem coordInner_symm (n k : ℕ) (α β : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    coordInner n k α β = coordInner n k β α := by
  simp only [coordInner_apply, mul_comm]

theorem coordInner_self_nonneg (n k : ℕ) (α : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    0 ≤ coordInner n k α α := by
  rw [coordInner_apply]
  exact Finset.sum_nonneg fun f _ => mul_self_nonneg _

theorem coordInner_self_eq_zero (n k : ℕ) {α : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (h0 : coordInner n k α α = 0) : α = 0 := by
  rw [coordInner_apply] at h0
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_self_nonneg _).mp h0
  have hb : α.toMultilinearMap = (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ).toMultilinearMap := by
    refine Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      fun v => ?_
    have := hz v (Finset.mem_univ _)
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [mul_self_eq_zero] at this
    simpa using this
  ext v
  exact congrArg (fun F => F v) hb

/-- The Whitney projection `π_x = ι_x ρ_x` on `Λᵏ (ℝⁿ)*`. -/
def wproj (k : ℕ) (x : M) :
    (EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (WM.ι k x).comp (WM.ρ k x)

omit [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem wproj_ι (k : ℕ) (x : M) (α : EM [⋀^Fin k]→L[ℝ] ℝ) :
    wproj WM k x (WM.ι k x α) = WM.ι k x α := by
  simp only [wproj, ContinuousLinearMap.comp_apply, Whitney.Data.ρ_ι]

/-- The degree-`k` part of the augmented pairing:
`⟨ρ_x α, ρ_x β⟩_g + ⟨(1 − π_x) α, (1 − π_x) β⟩_coord`. -/
def augPairDeg (k : ℕ) (x : M) :
    (EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α => WM.formCovec g k (WM.constForm k α) x
      map_add' := fun α β => ContinuousLinearMap.ext fun γ => by
        rw [_root_.add_apply, Whitney.Data.formCovec_apply, Whitney.Data.formCovec_apply,
          Whitney.Data.formCovec_apply, Whitney.Data.constForm_apply, Whitney.Data.constForm_apply,
          Whitney.Data.constForm_apply, map_add]
        exact metricExteriorInnerAt_add_left g x _ _ _
      map_smul' := fun r α => ContinuousLinearMap.ext fun γ => by
        rw [smul_apply, Whitney.Data.formCovec_apply, Whitney.Data.formCovec_apply,
          Whitney.Data.constForm_apply, Whitney.Data.constForm_apply, map_smul,
          RingHom.id_apply, smul_eq_mul]
        exact metricExteriorInnerAt_smul_left g x r _ _ } +
    (coordInner WM.n k).bilinearComp (ContinuousLinearMap.id ℝ _ - wproj WM k x)
      (ContinuousLinearMap.id ℝ _ - wproj WM k x)

theorem augPairDeg_apply (k : ℕ) (x : M) (α β : EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ) :
    augPairDeg WM g k x α β = metricExteriorInnerAt g x (WM.ρ k x α) (WM.ρ k x β) +
      coordInner WM.n k (α - wproj WM k x α) (β - wproj WM k x β) := by
  simp [augPairDeg, Whitney.Data.formCovec_apply, Whitney.Data.constForm_apply]

/-- **The augmented Whitney pairing** `P_x(u, v) = Σ_k ⟨ρ_x u_k, ρ_x v_k⟩_g + ⟨(1 − π_x) u_k, (1 − π_x) v_k⟩`.
It agrees with the metric pairing on `im ι_x` and is positive definite on the whole fibre. -/
def augPair (x : M) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n →L[ℝ] ℝ :=
  (augPairDeg WM g 0 x).bilinearComp Whitney.FormFibre4.pr₀ Whitney.FormFibre4.pr₀ +
    (augPairDeg WM g 1 x).bilinearComp Whitney.FormFibre4.pr₁ Whitney.FormFibre4.pr₁ +
    (augPairDeg WM g 2 x).bilinearComp Whitney.FormFibre4.pr₂ Whitney.FormFibre4.pr₂ +
    (augPairDeg WM g 3 x).bilinearComp Whitney.FormFibre4.pr₃ Whitney.FormFibre4.pr₃ +
    (augPairDeg WM g 4 x).bilinearComp fibrePr₄ fibrePr₄

theorem augPair_apply (x : M) (u v : Whitney.FormFibre4 WM.n) :
    augPair WM g x u v =
      augPairDeg WM g 0 x (Whitney.FormFibre4.pr₀ u) (Whitney.FormFibre4.pr₀ v) +
      augPairDeg WM g 1 x (Whitney.FormFibre4.pr₁ u) (Whitney.FormFibre4.pr₁ v) +
      augPairDeg WM g 2 x (Whitney.FormFibre4.pr₂ u) (Whitney.FormFibre4.pr₂ v) +
      augPairDeg WM g 3 x (Whitney.FormFibre4.pr₃ u) (Whitney.FormFibre4.pr₃ v) +
      augPairDeg WM g 4 x (fibrePr₄ u) (fibrePr₄ v) := by
  simp [augPair]

theorem augPairDeg_symm (k : ℕ) (x : M) (α β : EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ) :
    augPairDeg WM g k x α β = augPairDeg WM g k x β α := by
  rw [augPairDeg_apply, augPairDeg_apply, coordInner_symm]
  congr 1
  exact metricExteriorInnerAt_symm g x _ _

theorem augPairDeg_self_nonneg (k : ℕ) (x : M)
    (α : EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ) : 0 ≤ augPairDeg WM g k x α α := by
  rw [augPairDeg_apply]
  exact add_nonneg (metricExteriorInnerAt_self_nonneg g x _) (coordInner_self_nonneg _ _ _)

theorem augPairDeg_self_eq_zero (k : ℕ) (x : M)
    {α : EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ} (h0 : augPairDeg WM g k x α α = 0) :
    α = 0 := by
  rw [augPairDeg_apply] at h0
  have h1 := metricExteriorInnerAt_self_nonneg g x (WM.ρ k x α)
  have h2 := coordInner_self_nonneg WM.n k (α - wproj WM k x α)
  have hρ : WM.ρ k x α = 0 := (metricExteriorInnerAt_self_eq_zero g x _).mp (by linarith)
  have hπ : α - wproj WM k x α = 0 := coordInner_self_eq_zero WM.n k (by linarith)
  have hw : wproj WM k x α = 0 := by
    simp only [wproj, ContinuousLinearMap.comp_apply, hρ, map_zero]
  rw [hw, sub_zero] at hπ
  exact hπ

theorem augPair_symm (x : M) (u v : Whitney.FormFibre4 WM.n) :
    augPair WM g x u v = augPair WM g x v u := by
  rw [augPair_apply, augPair_apply, augPairDeg_symm WM g 0, augPairDeg_symm WM g 1,
    augPairDeg_symm WM g 2, augPairDeg_symm WM g 3, augPairDeg_symm WM g 4]

theorem augPair_pos (x : M) {u : Whitney.FormFibre4 WM.n} (hu : u ≠ 0) :
    0 < augPair WM g x u u := by
  rw [augPair_apply]
  have p0 := augPairDeg_self_nonneg WM g 0 x (Whitney.FormFibre4.pr₀ u)
  have p1 := augPairDeg_self_nonneg WM g 1 x (Whitney.FormFibre4.pr₁ u)
  have p2 := augPairDeg_self_nonneg WM g 2 x (Whitney.FormFibre4.pr₂ u)
  have p3 := augPairDeg_self_nonneg WM g 3 x (Whitney.FormFibre4.pr₃ u)
  have p4 := augPairDeg_self_nonneg WM g 4 x (fibrePr₄ u)
  by_contra hle
  push Not at hle
  have z0 := augPairDeg_self_eq_zero WM g 0 x (α := Whitney.FormFibre4.pr₀ u) (by linarith)
  have z1 := augPairDeg_self_eq_zero WM g 1 x (α := Whitney.FormFibre4.pr₁ u) (by linarith)
  have z2 := augPairDeg_self_eq_zero WM g 2 x (α := Whitney.FormFibre4.pr₂ u) (by linarith)
  have z3 := augPairDeg_self_eq_zero WM g 3 x (α := Whitney.FormFibre4.pr₃ u) (by linarith)
  have z4 := augPairDeg_self_eq_zero WM g 4 x (α := fibrePr₄ u) (by linarith)
  apply hu
  obtain ⟨a0, a1, a2, a3, a4⟩ := u
  change a0 = 0 at z0
  change a1 = 0 at z1
  change a2 = 0 at z2
  change a3 = 0 at z3
  change a4 = 0 at z4
  rw [z0, z1, z2, z3, z4]
  rfl

set_option maxSynthPendingDepth 3 in
/-- The augmented pairing is continuous in the point. -/
theorem continuous_augPairDeg (k : ℕ) :
    Continuous (augPairDeg WM g k) := by
  rw [continuous_clm_apply]
  intro α
  rw [continuous_clm_apply]
  intro β
  simp only [augPairDeg_apply]
  have hπ : ∀ γ : EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ,
      Continuous fun x => wproj WM k x γ := fun γ =>
    WM.continuous_formVec k (WM.constForm k γ)
  have hm : Continuous fun x => metricExteriorInnerAt g x (WM.ρ k x α) (WM.ρ k x β) :=
    (WM.continuous_formCovec g k (WM.constForm k α)).clm_apply continuous_const
  exact hm.add ((coordInner WM.n k).continuous₂.comp
    ((continuous_const.sub (hπ α)).prodMk (continuous_const.sub (hπ β))))

theorem continuous_augPair : Continuous (augPair WM g) := by
  have c : ∀ k (α β : EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ),
      Continuous fun x => augPairDeg WM g k x α β := fun k α β =>
    ((continuous_augPairDeg WM g k).clm_apply continuous_const).clm_apply continuous_const
  rw [continuous_clm_apply]
  intro u
  rw [continuous_clm_apply]
  intro v
  simp only [augPair_apply]
  exact ((((c 0 _ _).add (c 1 _ _)).add (c 2 _ _)).add (c 3 _ _)).add (c 4 _ _)

/-- The augmented pairing restricted along a continuous map is a
`PosPairing`. -/
theorem posPairing_augPair {X : Type*} [TopologicalSpace X] {f : X → M} (hf : Continuous f) :
    FibreTransport.PosPairing (fun x : X => augPair WM g (f x)) where
  cont := (continuous_augPair WM g).comp hf
  symm := fun x u v => augPair_symm WM g (f x) u v
  pos := fun x _u hu => augPair_pos WM g (f x) hu

/-- **On Whitney values of form tuples the augmented pairing is the metric fibre pairing**:
`P_x(u, ι_x Φ(x)) = ⟪ρ_x u, Φ(x)⟫_g`. -/
theorem augPair_formVec4 (x : M) (u : Whitney.FormFibre4 WM.n)
    (Φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) :
    augPair WM g x u (formVec4 WM Φ x) = fibrePair4 WM g Φ x u := by
  have key : ∀ (k : ℕ) (α : EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ)
      (a : TangentSpace 𝓘(ℝ, EM) x [⋀^Fin k]→L[ℝ] ℝ),
      augPairDeg WM g k x α (WM.ι k x a) = metricExteriorInnerAt g x a (WM.ρ k x α) := by
    intro k α a
    rw [augPairDeg_apply]
    erw [wproj_ι, sub_self, map_zero, add_zero, Whitney.Data.ρ_ι]
    exact metricExteriorInnerAt_symm g x _ _
  rw [augPair_apply]
  have e0 : Whitney.FormFibre4.pr₀ (formVec4 WM Φ x) = WM.ι 0 x (Φ.1 x) := rfl
  have e1 : Whitney.FormFibre4.pr₁ (formVec4 WM Φ x) = WM.ι 1 x (Φ.2.1 x) := rfl
  have e2 : Whitney.FormFibre4.pr₂ (formVec4 WM Φ x) = WM.ι 2 x (Φ.2.2.1 x) := rfl
  have e3 : Whitney.FormFibre4.pr₃ (formVec4 WM Φ x) = WM.ι 3 x (Φ.2.2.2.1 x) := rfl
  have e4 : fibrePr₄ (formVec4 WM Φ x) = WM.ι 4 x (Φ.2.2.2.2 x) := rfl
  rw [e0, e1, e2, e3, e4, key, key, key, key, key]
  simp only [fibrePair4, _root_.add_apply, ContinuousLinearMap.comp_apply,
    Whitney.Data.formCovec_apply]

end AugmentedPairing

end Collar

end IndexTheory
