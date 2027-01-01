import IndexTheory.Analysis.LeviHeatSymmetry

/-!
# The `y`-side identity from a transposed kernel

If the parametrix has a `P`-transpose, `P_x(a, Q_τ(x, z) b) = P_z(Qᵀ_τ(z, x) a, b)`, and the transpose
satisfies the `x`-side weak heat identity against a test `(h, Lh)` with error `Rᵀ`, then the
`y`-side identity of `LeviHeat.CoreHyp` holds for `h`:
`∂_τ ∫ Q_τ(x, z) h(z) = −∫ Q_τ(x, z) Lh(z) + ∫ R′_τ(x, z) h(z)`, with `R′` the `P`-transpose of `Rᵀ`.
The vector identity is read off from its pairings with every `a`, which separate points since `P` is
positive definite.

`pAdjoint P K` is the `P`-adjoint kernel, `P_x(a, Kᵖ_τ(x, z) b) = P_z(K_τ(z, x) a, b)`
(`pair_pAdjoint`), continuous when `K` and `P` are (`continuousOn_pAdjoint`); with `K = Rᵀ` it is the
`R′` of `hy_of_transpose`, so `hdualR` holds by construction.
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace IndexTheory

namespace LeviHeat

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A family of functionals on a finite-dimensional space is differentiable once its values on
every vector are. -/
theorem hasDerivAt_clm_of_apply {f : ℝ → V →L[ℝ] ℝ} {f' : V →L[ℝ] ℝ} {t : ℝ}
    (h : ∀ a, HasDerivAt (fun τ => f τ a) (f' a) t) : HasDerivAt f f' t := by
  classical
  let b := Module.finBasis ℝ V
  have hrep : ∀ g : V →L[ℝ] ℝ, g = ∑ i, g (b i) • (LinearMap.toContinuousLinearMap (b.coord i)) := by
    intro g
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hsum : HasDerivAt (fun τ => ∑ i, f τ (b i) • LinearMap.toContinuousLinearMap (b.coord i))
      (∑ i, f' (b i) • LinearMap.toContinuousLinearMap (b.coord i)) t :=
    HasDerivAt.fun_sum fun i _ =>
      (h (b i)).smul_const (LinearMap.toContinuousLinearMap (b.coord i) : V →L[ℝ] ℝ)
  rw [← hrep f'] at hsum
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ => hrep (f τ))

variable {P : X → V →L[ℝ] V →L[ℝ] ℝ}

/-- **`hy` from a transposed kernel.** -/
theorem hy_of_transpose (hpos : ∀ x u, u ≠ 0 → 0 < P x u u)
    {Q QT RT R' : ℝ → X → X → (V →L[ℝ] V)} {T : ℝ}
    (hQc : ContinuousOn (fun q : ℝ × X × X => Q q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hR'c : ContinuousOn (fun q : ℝ × X × X => R' q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hdual : ∀ τ x z a b, P x a (Q τ x z b) = P z (QT τ z x a) b)
    (hdualR : ∀ τ x z a b, P x a (R' τ x z b) = P z (RT τ z x a) b)
    {h Lh : X → V} (hh : Continuous h) (hLh : Continuous Lh)
    (hW : ∀ (x : X) (a : V), ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => Volterra.colPair μ P QT h r x a)
      (Volterra.colPair μ P RT h t x a - Volterra.colPair μ P QT Lh t x a) t) :
    ∀ τ ∈ Ioo 0 T, ∀ x, HasDerivAt (fun τ => ∫ z, Q τ x z (h z) ∂μ)
      (-(∫ z, Q τ x z (Lh z) ∂μ) + ∫ z, R' τ x z (h z) ∂μ) τ := by
  intro τ hτ x
  -- the pairing map `v ↦ (a ↦ P_x(a, v))` is injective, so it has a continuous left inverse
  let L : V →L[ℝ] (V →L[ℝ] ℝ) := (P x).flip
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => ?_
    by_contra hne
    have := hpos x v hne
    have h0 : P x v v = 0 := by
      have := congrArg (fun F : V →L[ℝ] ℝ => F v) hv
      simpa [L] using this
    linarith
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective (L : V →ₗ[ℝ] (V →L[ℝ] ℝ))
    (LinearMap.ker_eq_bot.mpr hL)
  let Gc : (V →L[ℝ] ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap G
  have hGL : ∀ v, Gc (L v) = v := fun v => by
    change G (L v) = v
    exact congrArg (fun F : V →ₗ[ℝ] V => F v) hG
  -- integrability of the columns
  have hint : ∀ {K : ℝ → X → X → (V →L[ℝ] V)},
      ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) →
      ∀ {k : X → V}, Continuous k → ∀ r, 0 < r → Integrable (fun z => K r x z (k z)) μ := by
    intro K hK k hk r hr
    have hc : Continuous fun z => K r x z (k z) :=
      (hK.comp_continuous (f := fun z : X => ((r, x, z) : ℝ × X × X))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun _ => ⟨hr, mem_univ _⟩)).clm_apply hk
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact Integrable.of_bound hc.aestronglyMeasurable C
      (Eventually.of_forall fun z => hC z (mem_univ z))
  -- pairing the column integrals with `a`
  have hpair : ∀ {K KT : ℝ → X → X → (V →L[ℝ] V)},
      ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) →
      (∀ r x z a b, P x a (K r x z b) = P z (KT r z x a) b) →
      ∀ {k : X → V}, Continuous k → ∀ r, 0 < r → ∀ a,
        L (∫ z, K r x z (k z) ∂μ) a = Volterra.colPair μ P KT k r x a := by
    intro K KT hK hd k hk r hr a
    change P x a (∫ z, K r x z (k z) ∂μ) = _
    rw [← (P x a).integral_comp_comm (hint hK hk r hr)]
    exact integral_congr_ae (Eventually.of_forall fun z => hd r x z a (k z))
  have hD : HasDerivAt (fun r => L (∫ z, Q r x z (h z) ∂μ))
      (L (-(∫ z, Q τ x z (Lh z) ∂μ) + ∫ z, R' τ x z (h z) ∂μ)) τ := by
    refine hasDerivAt_clm_of_apply fun a => ?_
    have h1 := hW x a τ hτ
    have hev : (fun r => L (∫ z, Q r x z (h z) ∂μ) a) =ᶠ[𝓝 τ]
        fun r => Volterra.colPair μ P QT h r x a := by
      filter_upwards [Ioi_mem_nhds hτ.1] with r hr
      exact hpair hQc hdual hh r hr a
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [map_add, map_neg, add_apply, neg_apply,
      hpair hQc hdual hLh τ hτ.1 a, hpair hR'c hdualR hh τ hτ.1 a]
    ring
  have := (Gc.hasFDerivAt.comp_hasDerivAt τ hD)
  simp only [Function.comp_def, hGL] at this
  exact this

end LeviHeat

namespace LeviHeat

section Adjoint

variable {X : Type*} [TopologicalSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem finrank_strongDual : Module.finrank ℝ (V →L[ℝ] ℝ) = Module.finrank ℝ V :=
  (LinearMap.toContinuousLinearMap.symm.finrank_eq).trans Subspace.dual_finrank_eq

variable (V) in
/-- A fixed identification of the dual with `V`. -/
def dualEquiv : (V →L[ℝ] ℝ) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq finrank_strongDual

/-- The Gram operator `v ↦ e(P_x v)` of the fibre pairing (read in `V` through `dualEquiv`). -/
def gram (P : X → V →L[ℝ] V →L[ℝ] ℝ) (x : X) : V →L[ℝ] V :=
  (dualEquiv V : (V →L[ℝ] ℝ) →L[ℝ] V).comp (P x)

omit [TopologicalSpace X] in
theorem isUnit_gram {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hpos : ∀ x u, u ≠ 0 → 0 < P x u u) (x : X) :
    IsUnit (gram P x) := by
  have hinj : Function.Injective (gram P x : V →ₗ[ℝ] V) := by
    intro u v huv
    by_contra hne
    have h0 : gram P x (u - v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr huv
    have h1 : P x (u - v) = 0 := (dualEquiv V).injective (by
      rw [map_zero]
      exact h0)
    have := hpos x (u - v) (sub_ne_zero.mpr hne)
    rw [h1] at this
    exact lt_irrefl _ this
  set L := LinearEquiv.ofInjectiveEndo (gram P x : V →ₗ[ℝ] V) hinj
  refine ⟨⟨gram P x, LinearMap.toContinuousLinearMap (L.symm : V →ₗ[ℝ] V), ?_, ?_⟩, rfl⟩
  · ext v
    exact L.apply_symm_apply v
  · ext v
    exact L.symm_apply_apply v

/-- **The `P`-adjoint kernel**: `Kᵖ_τ(x, z) = G_x⁻¹ ∘ e ∘ (b ↦ P_z(K_τ(z, x) ·, b))`. -/
def pAdjoint (P : X → V →L[ℝ] V →L[ℝ] ℝ) (K : ℝ → X → X → (V →L[ℝ] V)) (τ : ℝ) (x z : X) :
    V →L[ℝ] V :=
  (Ring.inverse (gram P x)).comp
    ((dualEquiv V : (V →L[ℝ] ℝ) →L[ℝ] V).comp ((P z).comp (K τ z x)).flip)

omit [TopologicalSpace X] in
/-- **The defining identity of the adjoint**: `P_x(a, Kᵖ_τ(x, z) b) = P_z(K_τ(z, x) a, b)`. -/
theorem pair_pAdjoint {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hPs : ∀ x u v, P x u v = P x v u)
    (hpos : ∀ x u, u ≠ 0 → 0 < P x u u) (K : ℝ → X → X → (V →L[ℝ] V)) (τ : ℝ) (x z : X)
    (a b : V) : P x a (pAdjoint P K τ x z b) = P z (K τ z x a) b := by
  obtain ⟨u, hu⟩ := isUnit_gram hpos x
  have hG : gram P x (pAdjoint P K τ x z b) =
      dualEquiv V (((P z).comp (K τ z x)).flip b) := by
    rw [pAdjoint, ContinuousLinearMap.comp_apply, ← hu, Ring.inverse_unit,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, u.mul_inv]
    rfl
  have hP : P x (pAdjoint P K τ x z b) = ((P z).comp (K τ z x)).flip b :=
    (dualEquiv V).injective hG
  rw [hPs, hP]
  rfl

/-- **Continuity of the adjoint kernel** at positive times. -/
theorem continuousOn_pAdjoint {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : Continuous P)
    (hpos : ∀ x u, u ≠ 0 → 0 < P x u u) {K : ℝ → X → X → (V →L[ℝ] V)}
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × X × X => pAdjoint P K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  have hgram : Continuous (gram P) := continuous_const.clm_comp hP
  have hinv : Continuous fun x => Ring.inverse (gram P x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨u, hu⟩ := isUnit_gram hpos x
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact h.comp hgram.continuousAt
  have hKs : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.2 q.2.1) (Ioi 0 ×ˢ univ) :=
    hK.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd |>.prodMk
      (continuous_fst.comp continuous_snd))).continuousOn fun q hq => ⟨hq.1, mem_univ _⟩
  have hPz : Continuous fun q : ℝ × X × X => P q.2.2 :=
    hP.comp (continuous_snd.comp continuous_snd)
  have hflip : Continuous fun A : V →L[ℝ] V →L[ℝ] ℝ => A.flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous
  exact (hinv.comp (continuous_fst.comp continuous_snd)).continuousOn.clm_comp
    (continuousOn_const.clm_comp (hflip.comp_continuousOn (hPz.continuousOn.clm_comp hKs)))

end Adjoint

end LeviHeat

end IndexTheory
