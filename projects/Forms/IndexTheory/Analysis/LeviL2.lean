import IndexTheory.Analysis.LeviHeatSymmetry
import IndexTheory.Analysis.KernelTraceFormula
import IndexTheory.Analysis.FibreTransport

/-!
# The Levi heat operators on `L²`

For a parametrix with `LeviHeat.CoreHyp` and a positive-definite fibre pairing `P`, the Levi kernel
`E_t` (transported to the Euclidean fibre by `B_x`) defines heat operators `T_t` on `L²(X; ℝᴺ)` for
`0 < t < T/2`. We show:

* `levi_comp`: `E_{t+s}(y, y′) = ∫ E_s(y, x) ∘ E_t(x, y′) dμ(x)` (from symmetry, the semigroup law in
  pairing form, and positive definiteness);
* `T_t` is compact and self-adjoint, `T_{2t} = T_t ∘ T_t`, and its diagonal sum over every countable
  Hilbert basis is `∫ tr E_{2t}(x, x) dμ(x)`;
* `heatOp_injective`: `T_t` is injective, provided the core tests are dense in `L²`
  (`P_t f = 0 ⇒ P_{t/2ⁿ} f = 0`, and `P_s h → h` uniformly for core tests `h`).
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

namespace IndexTheory

namespace LeviL2

open FibreTransport KernelBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β : ℝ}
  {QL R' RL : ℝ → X → X → (V →L[ℝ] V)} {S : Set ((X →ᵇ V) × (X →ᵇ V))} {A' : ℝ}

/-- The Levi kernel at a fixed time is jointly continuous. -/
theorem continuous_levi (H : Volterra.ParametrixHyp μ Q R T A a β) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Continuous fun p : X × X => Volterra.levi μ Q R H.hRc t p.1 p.2 :=
  (H.continuousOn_levi μ).comp_continuous (f := fun p : X × X => ((t, p.1, p.2) : ℝ × X × X))
    (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)) (fun _ => ⟨ht, mem_univ _⟩)

/-- **Kernel form of the semigroup law**: `E_{t+s}(y, y′) = ∫ E_s(y, x) ∘ E_t(x, y′) dμ(x)`. -/
theorem levi_comp (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') (hP : PosPairing P) {t s : ℝ} (ht : 0 < t)
    (hs : 0 < s) (hts : t + s < T / 2) (y y' : X) :
    Volterra.levi μ Q R H.hRc (t + s) y y' =
      ∫ x, (Volterra.levi μ Q R H.hRc s y x).comp (Volterra.levi μ Q R H.hRc t x y') ∂μ := by
  have hT := H.hT
  have hsT : s ∈ Ioo 0 T := ⟨hs, by linarith⟩
  have htT : t ∈ Ioo 0 T := ⟨ht, by linarith⟩
  have hEs := continuous_levi μ H hsT
  have hEt := continuous_levi μ H htT
  have hc : Continuous fun x => (Volterra.levi μ Q R H.hRc s y x).comp
      (Volterra.levi μ Q R H.hRc t x y') :=
    (hEs.comp (continuous_const.prodMk continuous_id : Continuous fun x : X => (y, x))).clm_comp
      (hEt.comp (continuous_id.prodMk continuous_const : Continuous fun x : X => (x, y')))
  have hi := integrable_of_continuous'' μ hc
  ext1 b'
  set w := Volterra.levi μ Q R H.hRc (t + s) y y' b' -
    (∫ x, (Volterra.levi μ Q R H.hRc s y x).comp (Volterra.levi μ Q R H.hRc t x y') ∂μ) b'
  have hall : ∀ b, P y b w = 0 := by
    intro b
    rw [map_sub, LeviHeat.levi_pairing_semigroup μ H D y y' b b' ht hs hts,
      ContinuousLinearMap.integral_apply hi, ← (P y b).integral_comp_comm (hi.apply_continuousLinearMap _)]
    rw [sub_eq_zero]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ContinuousLinearMap.comp_apply]
    rw [LeviHeat.levi_symmetry μ H D y x b _ ⟨hs, by linarith⟩, hP.symm]
  by_contra hw
  have h1 := hP.pos y w (sub_ne_zero.mpr hw)
  rw [hall w] at h1
  exact lt_irrefl _ h1

variable (hP : PosPairing P)

/-- The transported Levi kernel. -/
def kE (H : Volterra.ParametrixHyp μ Q R T A a β) (t : ℝ) (x y : X) : Fib V →L[ℝ] Fib V :=
  tk hP (fun x y => Volterra.levi μ Q R H.hRc t x y) x y

theorem continuous_kE (H : Volterra.ParametrixHyp μ Q R T A a β) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Continuous fun p : X × X => kE μ hP H t p.1 p.2 :=
  continuous_tk hP (continuous_levi μ H ht)

/-- The heat operator `T_t` on `L²(X; ℝᴺ)`. -/
def heatOp (H : Volterra.ParametrixHyp μ Q R T A a β) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Lp (Fib V) 2 μ →L[ℝ] Lp (Fib V) 2 μ :=
  KernelOp.kernelOp μ (continuous_kE μ hP H ht)

theorem kE_symm (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {t : ℝ} (ht : t ∈ Ioo 0 (T / 2)) (x y : X) :
    kE μ hP H t y x = ContinuousLinearMap.adjoint (kE μ hP H t x y) :=
  tk_symm hP (fun y y' b b' => LeviHeat.levi_symmetry μ H D y y' b b' ht) x y

theorem kE_comp (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {t : ℝ} (ht : 0 < t) (htT : t + t < T / 2)
    (x z : X) :
    kE μ hP H (t + t) x z = ∫ y, (kE μ hP H t x y).comp (kE μ hP H t y z) ∂μ :=
  tk_comp hP μ (continuous_levi μ H ⟨ht, by linarith [H.hT]⟩)
    (fun x z => levi_comp μ H D hP ht ht htT x z) x z

theorem heatOp_isSelfAdjoint (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {t : ℝ} (ht : t ∈ Ioo 0 (T / 2))
    (htT : t ∈ Ioo 0 T) : IsSelfAdjoint (heatOp μ hP H htT) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr
    (KernelOp.kernelOp_isSymmetric μ _ (kE_symm μ hP H D ht))

theorem heatOp_isCompact (H : Volterra.ParametrixHyp μ Q R T A a β) {t : ℝ}
    (htT : t ∈ Ioo 0 T) : IsCompactOperator (heatOp μ hP H htT) :=
  KernelOp.isCompactOperator_kernelOp μ _

/-- `T_{2t} = T_t ∘ T_t`. -/
theorem heatOp_double (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {t : ℝ} (ht : 0 < t) (htT : t + t < T / 2)
    (h1 : t ∈ Ioo 0 T) (h2 : t + t ∈ Ioo 0 T) :
    heatOp μ hP H h2 = (heatOp μ hP H h1).comp (heatOp μ hP H h1) :=
  KernelOp.kernelOp_comp μ _ _ (kE_comp μ hP H D ht htT)

/-- **The trace formula**: the diagonal sum of `T_{2t}` over every countable Hilbert basis is
`∫ tr E_{2t}(x, x) dμ(x)`. -/
theorem hasSum_heatOp (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {t : ℝ} (ht : 0 < t) (htT : t + t < T / 2)
    (h2 : t + t ∈ Ioo 0 T) {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp (Fib V) 2 μ)) :
    HasSum (fun i => ⟪heatOp μ hP H h2 (e i), e i⟫_ℝ)
      (∫ x, LinearMap.trace ℝ V (Volterra.levi μ Q R H.hRc (t + t) x x).toLinearMap ∂μ) := by
  have h1 : t ∈ Ioo 0 T := ⟨ht, by linarith [H.hT]⟩
  have h := KernelOp.hasSum_inner_eq_integral_trace μ (continuous_kE μ hP H h1)
    (continuous_kE μ hP H h2) (kE_comp μ hP H D ht htT)
    (kE_symm μ hP H D ⟨ht, by linarith⟩) e
  have htr : ∀ x, LinearMap.trace ℝ (Fib V) (kE μ hP H (t + t) x x).toLinearMap =
      LinearMap.trace ℝ V (Volterra.levi μ Q R H.hRc (t + t) x x).toLinearMap := fun x =>
    trace_tk hP (fun x y => Volterra.levi μ Q R H.hRc (t + t) x y) x
  simp only [htr] at h
  exact h

/-- The section `x ↦ B_x h(x)`. -/
def bcfB (h : X →ᵇ V) : X →ᵇ Fib V :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => B hP x (h x),
    (continuous_B hP).clm_apply h.continuous⟩

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
theorem bcfB_apply (h : X →ᵇ V) (x : X) : bcfB hP h x = B hP x (h x) := rfl

/-- **Uniform convergence `T_s h → h` for core tests**, with a rate. -/
theorem exists_norm_heat_sub_le (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {p : (X →ᵇ V) × (X →ᵇ V)} (hp : p ∈ S) :
    ∃ K : ℝ, ∀ s (hs : s ∈ Ioo 0 (T / 2)), ∀ x,
      ‖KernelOp.kApplyCLM μ (continuous_kE μ hP H ⟨hs.1, hs.2.trans (by linarith [H.hT])⟩)
        (BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1)) x - bcfB hP p.1 x‖ ≤
        K * s ^ (1 - β) := by
  have hT := H.hT
  have hT2 : 0 < T / 2 := by linarith
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    D.hP.continuousOn
  have hM : ∀ x, ‖P x‖ ≤ max MP 0 := fun x => (hMP x (mem_univ x)).trans (le_max_left _ _)
  obtain ⟨CB, hCB⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_Binv hP).continuousOn
  have hCB' : ∀ x, ‖Binv hP x‖ ≤ max CB 0 := fun x => (hCB x (mem_univ x)).trans (le_max_left _ _)
  obtain ⟨C, hC0, hcolb⟩ := LeviHeat.exists_colb μ H
  have hβ1 := H.hβ1
  set K := max MP 0 * ‖p.2‖ * C * (1 / (1 - β)) * max CB 0 with hK
  refine ⟨K, fun s hs x => ?_⟩
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans (by linarith)⟩
  -- the weak identities of `E` for the core pair `p`
  have e_ell : ∀ (y : X) (b : V) (k : X →ᵇ V) (r : ℝ), r ≤ T / 2 →
      HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y b r k =
        Volterra.colPair μ P (Volterra.levi μ Q R H.hRc) k r y b := by
    intro y b k r hr
    simp only [HeatSymmetry.ell, Volterra.colPair, LeviHeat.leviT_eq μ H hr]
  have hW : ∀ (y : X) (b : V), ∀ r ∈ Ioo 0 (T / 2),
      HasDerivAt (fun r => HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y b r p.1)
        (-HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y b r p.2) r := by
    intro y b r hr
    have h := H.levi_hasDerivAt μ D.hP (D.hSt p hp) y b ⟨hr.1, hr.2.trans (by linarith)⟩
    rw [e_ell y b p.2 r hr.2.le]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr.2] with r' hr'
    exact e_ell y b p.1 r' (le_of_lt hr')
  have hI : ∀ (y : X) (b : V), Tendsto (fun r => HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y b r p.1)
      (𝓝[>] 0) (𝓝 (P y b (p.1 y))) := by
    intro y b
    refine (H.levi_tendsto μ D.hP (D.hSt p hp) y b).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT2] with r hr
    exact (e_ell y b p.1 r hr.2.le).symm
  -- the value of `T_s (B h)` at `x`
  have hEc := continuous_levi μ H hsT
  have hi : Integrable (fun y => Volterra.levi μ Q R H.hRc s x y (p.1 y)) μ :=
    integrable_of_continuous'' μ ((hEc.comp (continuous_const.prodMk continuous_id :
      Continuous fun y : X => (x, y))).clm_apply p.1.continuous)
  have hval : KernelOp.kApplyCLM μ (continuous_kE μ hP H hsT)
      (BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1)) x =
      B hP x (∫ y, Volterra.levi μ Q R H.hRc s x y (p.1 y) ∂μ) := by
    rw [KernelOp.kApplyCLM_apply, ← (B hP x).integral_comp_comm hi]
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1)] with y hy
    rw [hy, bcfB_apply]
    show B hP x (Volterra.levi μ Q R H.hRc s x y (Binv hP y (B hP y (p.1 y)))) = _
    rw [Binv_B]
  rw [hval, bcfB_apply, ← map_sub]
  set α := (∫ y, Volterra.levi μ Q R H.hRc s x y (p.1 y) ∂μ) - p.1 x with hα
  -- `‖B_x α‖² = P_x(α, α)` is the initial-condition error at `x` tested with `α`
  have hsq : ‖B hP x α‖ ^ 2 =
      HeatSymmetry.ell μ P (LeviHeat.leviT μ H) x α s p.1 - P x α (p.1 x) := by
    rw [← real_inner_self_eq_norm_sq, inner_B]
    have e0 : P x α α = P x (∫ y, Volterra.levi μ Q R H.hRc s x y (p.1 y) ∂μ) α -
        P x (p.1 x) α := by
      rw [show P x α α = P x ((∫ y, Volterra.levi μ Q R H.hRc s x y (p.1 y) ∂μ) - p.1 x) α
        from rfl]
      simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
    have e1 : P x (∫ y, Volterra.levi μ Q R H.hRc s x y (p.1 y) ∂μ) α =
        ∫ y, P x (Volterra.levi μ Q R H.hRc s x y (p.1 y)) α ∂μ := by
      have := ((P x).flip α).integral_comp_comm hi
      simp only [ContinuousLinearMap.flip_apply] at this
      exact this.symm
    rw [e0, e1, e_ell x α p.1 s hs.2.le, Volterra.colPair, hP.symm x (p.1 x) α]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show P x (Volterra.levi μ Q R H.hRc s x y (p.1 y)) α =
      P y (Volterra.levi μ Q R H.hRc s y x α) (p.1 y)
    rw [hP.symm, LeviHeat.levi_symmetry μ H D x y α (p.1 y) hs, hP.symm]
  have hq := HeatSymmetry.abs_ell_sub_le_of μ (LeviHeat.continuousOn_leviT μ H) D.hP hβ1 hC0 hM
    hcolb x α (hW x α) (hI x α) hs
  set n := ‖B hP x α‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hαle : ‖α‖ ≤ max CB 0 * n := by
    calc ‖α‖ = ‖Binv hP x (B hP x α)‖ := by rw [Binv_B]
      _ ≤ ‖Binv hP x‖ * n := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max CB 0 * n := mul_le_mul_of_nonneg_right (hCB' x) hn0
  have h1β : 0 < 1 - β := by linarith
  have hsp : 0 ≤ s ^ (1 - β) := Real.rpow_nonneg hs.1.le _
  have hfac : 0 ≤ max MP 0 * ‖p.2‖ * C * (s ^ (1 - β) / (1 - β)) := by positivity
  have hK0 : 0 ≤ K * s ^ (1 - β) := by rw [hK]; positivity
  have h3 : n * n ≤ (K * s ^ (1 - β)) * n := by
    calc n * n = n ^ 2 := by ring
      _ = HeatSymmetry.ell μ P (LeviHeat.leviT μ H) x α s p.1 - P x α (p.1 x) := hsq
      _ ≤ |HeatSymmetry.ell μ P (LeviHeat.leviT μ H) x α s p.1 - P x α (p.1 x)| := le_abs_self _
      _ ≤ max MP 0 * ‖α‖ * ‖p.2‖ * C * (s ^ (1 - β) / (1 - β)) := hq
      _ = (max MP 0 * ‖p.2‖ * C * (s ^ (1 - β) / (1 - β))) * ‖α‖ := by ring
      _ ≤ (max MP 0 * ‖p.2‖ * C * (s ^ (1 - β) / (1 - β))) * (max CB 0 * n) :=
          mul_le_mul_of_nonneg_left hαle hfac
      _ = (K * s ^ (1 - β)) * n := by rw [hK]; ring
  rcases hn0.eq_or_lt with h | h
  · rw [← h]
    exact hK0
  · exact le_of_mul_le_mul_right h3 h

theorem heatOp_congr (H : Volterra.ParametrixHyp μ Q R T A a β) {t₁ t₂ : ℝ} (h : t₁ = t₂)
    (h₁ : t₁ ∈ Ioo 0 T) (h₂ : t₂ ∈ Ioo 0 T) : heatOp μ hP H h₁ = heatOp μ hP H h₂ := by
  subst h
  rfl

/-- **Injectivity of the heat operators**, assuming the core tests are dense in `L²`. -/
theorem heatOp_injective (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A')
    (hdense : ∀ f : Lp (Fib V) 2 μ, (∀ p ∈ S,
      ⟪f, BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1)⟫_ℝ = 0) → f = 0)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2)) (hτT : τ ∈ Ioo 0 T) :
    Function.Injective (heatOp μ hP H hτT) := by
  have hT := H.hT
  have hβ1 := H.hβ1
  set s : ℕ → ℝ := fun n => τ * (1 / 2) ^ n with hs
  have hs_pos : ∀ n, 0 < s n := fun n => mul_pos hτ.1 (pow_pos (by norm_num) n)
  have hs_le : ∀ n, s n ≤ τ := fun n =>
    mul_le_of_le_one_right hτ.1.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hsT2 : ∀ n, s n ∈ Ioo 0 (T / 2) := fun n => ⟨hs_pos n, (hs_le n).trans_lt hτ.2⟩
  have hsT : ∀ n, s n ∈ Ioo 0 T := fun n => ⟨hs_pos n, (hsT2 n).2.trans (by linarith)⟩
  have hsucc : ∀ n, s (n + 1) + s (n + 1) = s n := fun n => by
    simp only [hs, pow_succ]
    ring
  have hsymm : ∀ n (f g : Lp (Fib V) 2 μ),
      ⟪heatOp μ hP H (hsT n) f, g⟫_ℝ = ⟪f, heatOp μ hP H (hsT n) g⟫_ℝ := fun n f g =>
    KernelOp.kernelOp_isSymmetric μ (continuous_kE μ hP H (hsT n)) (kE_symm μ hP H D (hsT2 n)) f g
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  -- `P_{τ/2ⁿ} f = 0`
  have hzero : ∀ n, heatOp μ hP H (hsT n) f = 0 := by
    intro n
    induction n with
    | zero =>
      rw [heatOp_congr μ hP H (by simp [hs] : s 0 = τ) (hsT 0) hτT]
      exact hf
    | succ n ih =>
      have hd := heatOp_double μ hP H D (hs_pos (n + 1)) (by rw [hsucc]; exact (hsT2 n).2)
        (hsT (n + 1)) (by rw [hsucc]; exact hsT n)
      rw [← heatOp_congr μ hP H (hsucc n) (by rw [hsucc]; exact hsT n) (hsT n), hd,
        ContinuousLinearMap.comp_apply] at ih
      have h2 : ‖heatOp μ hP H (hsT (n + 1)) f‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hsymm (n + 1) f, ih, inner_zero_right]
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  -- `f` is orthogonal to the core
  have horth : ∀ p ∈ S,
      ⟪f, BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1)⟫_ℝ = 0 := by
    intro p hp
    set G := BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1) with hG
    obtain ⟨K, hK⟩ := exists_norm_heat_sub_le μ hP H D hp
    set c : ℝ := ‖(BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ :
      (X →ᵇ Fib V) →L[ℝ] Lp (Fib V) 2 μ)‖ with hc
    have hbd : ∀ n, ‖heatOp μ hP H (hsT n) G - G‖ ≤ c * max (K * s n ^ (1 - β)) 0 := by
      intro n
      have e : heatOp μ hP H (hsT n) G - G = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ
          (KernelOp.kApplyCLM μ (continuous_kE μ hP H (hsT n)) G - bcfB hP p.1) := by
        rw [map_sub]
        rfl
      rw [e]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (BoundedContinuousFunction.norm_le (le_max_right _ _)).mpr fun x => ?_
      exact (hK (s n) (hsT2 n) x).trans (le_max_left _ _)
    have hs0 : Tendsto s atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul τ
      rwa [mul_zero] at this
    have hpow : Tendsto (fun n => s n ^ (1 - β)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (1 - β) (Or.inr (by linarith))).tendsto.comp hs0
      rwa [Real.zero_rpow (by linarith)] at h
    have hlim0 : Tendsto (fun n => c * max (K * s n ^ (1 - β)) 0) atTop (𝓝 0) := by
      have h := ((hpow.const_mul K).max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul c
      rw [mul_zero, max_self, mul_zero] at h
      exact h
    have hconv : Tendsto (fun n => heatOp μ hP H (hsT n) G) atTop (𝓝 G) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) hbd hlim0
    have h1 : Tendsto (fun n => ⟪f, heatOp μ hP H (hsT n) G⟫_ℝ) atTop (𝓝 ⟪f, G⟫_ℝ) :=
      tendsto_const_nhds.inner hconv
    have h2 : ∀ n, ⟪f, heatOp μ hP H (hsT n) G⟫_ℝ = 0 := fun n => by
      rw [← hsymm n, hzero n, inner_zero_left]
    simp only [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  exact hdense f horth

end LeviL2

end IndexTheory
