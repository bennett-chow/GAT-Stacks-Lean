import IndexTheory.EllReg.SeqStar

/-!
# Weakly harmonic continuous forms are smooth, in every degree

A continuous `m`-form `w` on an open set `Ω` of an oriented Riemannian four-manifold with
`∫ ⟨w, Δ_m ψ⟩ = 0` for every smooth `m`-form `ψ` compactly supported in `Ω` is smooth on `Ω`
(`contMDiffOn_weakHodgeLap0` … `contMDiffOn_weakHodgeLap4`).

Near a point `p`, write `θ w` (`θ` a cutoff) in the frame of the form bundle at `p`, approximate
its continuous coefficients uniformly by smooth functions (smooth partitions of unity), and apply
the sequence-level regularity `SeqRegular` to the approximants. The smooth representative agrees
with `w` near `p`: both pair equally with all test forms `ψ • frameⱼ`, and continuous functions
with equal integrals against all bumps agree.
-/

noncomputable section

open Set Filter Topology Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace EllReg

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "𝓘₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

section Frames

variable {m : ℕ} {U : Type} [TopologicalSpace U] [ChartedSpace E4 U] [IsManifold 𝓘₄ ∞ U]

private local instance ctrFD : FiniteDimensional ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E4)).finiteDimensional_of_finite

/-- Frame coordinates of a continuous section are continuous on the base set. -/
theorem continuousOn_crd_of_continuousOn (c : U) {O : Set U}
    {σ : ∀ x : U, TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContinuousOn (fun x => (⟨x, σ x⟩ : TotalSpace (E4 [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ))) O)
    (i : Fin (Module.finrank ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ))) :
    ContinuousOn (fun x => crd c i (σ x)) (O ∩ (formTriv (m := m) (E := E4) c).baseSet) := by
  have hmaps : MapsTo (fun x => (⟨x, σ x⟩ : TotalSpace (E4 [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ)))
      (O ∩ (formTriv (m := m) (E := E4) c).baseSet) (formTriv (m := m) (E := E4) c).source :=
    fun x hx => (formTriv (m := m) (E := E4) c).mem_source.mpr hx.2
  have h := (formTriv (m := m) (E := E4) c).continuousOn.comp (hσ.mono inter_subset_left) hmaps
  have h2 := continuous_snd.comp_continuousOn h
  have hrepr : Continuous (fun v : E4 [⋀^Fin m]→L[ℝ] ℝ => (fibreBasis m E4).repr v i) :=
    ((fibreBasis m E4).coord i).continuous_of_finiteDimensional
  exact hrepr.comp_continuousOn h2

/-- A frame combination with smooth coefficients vanishing off a closed part of the base set is
a smooth section. -/
theorem contMDiff_frameSum (c : U) {K₁ : Set U} (hK₁ : IsClosed K₁)
    (hK₁B : K₁ ⊆ (formTriv (m := m) (E := E4) c).baseSet)
    (f : Fin (Module.finrank ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ)) → U → ℝ)
    (hf : ∀ i, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (f i)) (hf0 : ∀ i, ∀ x ∉ K₁, f i x = 0) :
    ContMDiff 𝓘₄ (ModelWithCorners.prod 𝓘₄ 𝓘(ℝ, E4 [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, ∑ i, f i x • frame (m := m) c i x⟩ : TotalSpace (E4 [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ))) := by
  intro x
  by_cases hx : x ∈ (formTriv (m := m) (E := E4) c).baseSet
  · have hB := (formTriv (m := m) (E := E4) c).open_baseSet.mem_nhds hx
    exact ContMDiffAt.sum_section (fun i _ =>
      (hf i x).smul_section ((contMDiffOn_frame (m := m) c i).contMDiffAt hB))
  · have hxK : x ∉ K₁ := fun h => hx (hK₁B h)
    have hev : (fun y => (⟨y, ∑ i, f i y • frame (m := m) c i y⟩ :
        TotalSpace (E4 [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ))) =ᶠ[𝓝 x]
        fun y => (⟨y, 0⟩ : TotalSpace (E4 [⋀^Fin m]→L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ)) := by
      filter_upwards [hK₁.isOpen_compl.mem_nhds hxK] with y hy
      simp only [hf0 _ y hy, zero_smul, Finset.sum_const_zero]
    exact ((contMDiff_id.zero_bundle (F := E4 [⋀^Fin m]→L[ℝ] ℝ)
      (V := fun x : U => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ)) x).congr_of_eventuallyEq hev

end Frames

section Main

variable {m : ℕ} {U : Type} [TopologicalSpace U] [ChartedSpace E4 U] [IsManifold 𝓘₄ ∞ U]
  [T2Space U] [SigmaCompactSpace U]

private local instance ctrFD' : FiniteDimensional ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E4)).finiteDimensional_of_finite
private local instance ctrMeas : MeasurableSpace U := borel U
private local instance ctrBorel : BorelSpace U := ⟨rfl⟩

/-- **Local smooth representative of a weakly harmonic continuous form.** -/
theorem exists_smooth_eq_of_seqRegular (g : SmoothRiemannianMetric 𝓘₄ U)
    (Δ : DifferentialForm 𝓘₄ U m → DifferentialForm 𝓘₄ U m) (hΔ : SeqRegular g Δ)
    (hsupp : ∀ ψ, closure {x | Δ ψ x ≠ 0} ⊆ closure {x | ψ x ≠ 0})
    {Ω : Set U} (hΩ : IsOpen Ω) {w : ∀ x : U, TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ}
    (hw : ContinuousOn (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ))) Ω)
    (hweak : ∀ ψ : DifferentialForm 𝓘₄ U m, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      ∫ x, metricExteriorInnerAt g x (w x) (Δ ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g = 0)
    {p : U} (hp : p ∈ Ω) :
    ∃ O : Set U, IsOpen O ∧ p ∈ O ∧ ∃ v : DifferentialForm 𝓘₄ U m, ∀ x ∈ O, w x = v x := by
  classical
  have : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E4 U
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace E4 U
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘₄) (M := U) g
  let _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘₄) (M := U) g
  let μ := riemannianVolumeMeasure (I := 𝓘₄) (M := U) g
  let B : Set U := (formTriv (m := m) (E := E4) p).baseSet
  have hBo : IsOpen B := (formTriv (m := m) (E := E4) p).open_baseSet
  have hpB : p ∈ B := mem_baseSet_trivializationAt (E4 [⋀^Fin m]→L[ℝ] ℝ)
    (fun x : U => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ) p
  -- compact neighbourhoods and cutoffs
  obtain ⟨K₁, hK₁, hpK₁, hK₁s⟩ := exists_compact_subset (hΩ.inter hBo) ⟨hp, hpB⟩
  obtain ⟨K₀, hK₀, hpK₀, hK₀s⟩ := exists_compact_subset isOpen_interior hpK₁
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘₄
    (n := (⊤ : ℕ∞)) (isClosed_singleton (x := p)) (singleton_subset_iff.mpr hpK₀)
  obtain ⟨θ₂, hθ₂1, hθ₂0, hθ₂r⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘₄
    (n := (⊤ : ℕ∞)) hK₀.isClosed hK₀s
  have hK₀K₁ : K₀ ⊆ K₁ := hK₀s.trans interior_subset
  have hK₁B : K₁ ⊆ B := fun x hx => (hK₁s hx).2
  have hK₁Ω : K₁ ⊆ Ω := fun x hx => (hK₁s hx).1
  have hθK₀ : tsupport θ ⊆ K₀ :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hθ0 x h)) hK₀.isClosed
  have hθ₂K₀ : ∀ x ∈ K₀, θ₂ x = 1 := fun x hx =>
    ((eventually_nhdsSet_iff_forall.mp hθ₂1) x hx).self_of_nhds
  obtain ⟨O₁, hO₁1, hO₁o, hpO₁⟩ :=
    mem_nhds_iff.mp ((eventually_nhdsSet_iff_forall.mp hθ1) p rfl)
  have hO₁K₀ : O₁ ⊆ K₀ := by
    intro x hx
    by_contra h
    have h1 := hθ0 x h
    rw [hO₁1 hx] at h1
    exact one_ne_zero h1
  -- coefficients
  let a := fun (i : Fin (Module.finrank ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ))) (x : U) => crd p i (w x)
  have ha : ∀ i, ContinuousOn (a i) (Ω ∩ B) := fun i => continuousOn_crd_of_continuousOn p hw i
  let b := fun (i : Fin (Module.finrank ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ))) (x : U) => θ x * a i x
  have hb : ∀ i, Continuous (b i) := fun i =>
    continuous_mul_of_continuousOn_of_tsupport_subset (hΩ.inter hBo) θ.contMDiff.continuous (ha i)
      (hθK₀.trans (hK₀K₁.trans hK₁s))
  have hb0 : ∀ i, ∀ x ∉ K₀, b i x = 0 := fun i x hx => by
    simp only [b, hθ0 x hx, zero_mul]
  -- smooth approximants of the coefficients
  have happrox : ∀ (n : ℕ) (i : Fin (Module.finrank ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ))),
      ∃ G : C^∞⟮𝓘₄, U; 𝓘(ℝ, ℝ), ℝ⟯, ∀ x, G x ∈ Metric.ball (b i x) (1 / ((n : ℝ) + 1)) := by
    intro n i
    refine exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘₄
      (fun x => convex_ball (b i x) (1 / ((n : ℝ) + 1))) (fun x => ⟨b i x, ?_⟩)
    filter_upwards [(hb i).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (b i x) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))] with y hy
    exact Metric.mem_ball_comm.mp hy
  choose G hG using happrox
  let c := fun (n : ℕ) (i : Fin (Module.finrank ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ))) (x : U) =>
    θ₂ x * G n i x
  have hc : ∀ n i, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (c n i) := fun n i =>
    θ₂.contMDiff.mul (G n i).contMDiff
  have hc0 : ∀ n i, ∀ x ∉ K₁, c n i x = 0 := fun n i x hx => by
    simp only [c, hθ₂0 x hx, zero_mul]
  have hcb : ∀ n i x, |c n i x - b i x| ≤ 1 / ((n : ℝ) + 1) := by
    intro n i x
    have hbθ : b i x = θ₂ x * b i x := by
      by_cases hx : x ∈ K₀
      · rw [hθ₂K₀ x hx, one_mul]
      · rw [hb0 i x hx, mul_zero]
    have h1 : c n i x - b i x = θ₂ x * (G n i x - b i x) := by
      show θ₂ x * G n i x - b i x = _
      conv_lhs => rw [hbθ]
      ring
    have h2 : |G n i x - b i x| < 1 / ((n : ℝ) + 1) := by
      have := hG n i x
      rwa [Metric.mem_ball, Real.dist_eq] at this
    rw [h1, abs_mul]
    have h3 : |θ₂ x| ≤ 1 := by
      rw [abs_of_nonneg (hθ₂r x).1]
      exact (hθ₂r x).2
    calc |θ₂ x| * |G n i x - b i x| ≤ 1 * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul h3 h2.le (abs_nonneg _) zero_le_one
      _ = 1 / ((n : ℝ) + 1) := one_mul _
  -- the approximating forms
  let α : ℕ → DifferentialForm 𝓘₄ U m := fun n =>
    ⟨fun x => ∑ i, c n i x • frame (m := m) p i x,
      contMDiff_frameSum p hK₁.isClosed hK₁B (c n) (hc n) (hc0 n)⟩
  have hαapp : ∀ n x, α n x = ∑ i, c n i x • frame (m := m) p i x := fun n x => rfl
  have hα0 : ∀ n, ∀ x ∉ K₁, α n x = 0 := fun n x hx => by
    rw [hαapp]
    simp only [hc0 n _ x hx, zero_smul, Finset.sum_const_zero]
  have hαc : ∀ n, IsCompact (closure {x | α n x ≠ 0}) := fun n =>
    hK₁.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => by by_contra h; exact hx (hα0 n x h)) hK₁.isClosed)
  -- Gram bound on `K₁`
  have hGb : ∀ i j, ∃ C : ℝ, ∀ x ∈ K₁, |gramMat (m := m) g p x i j| ≤ C := by
    intro i j
    obtain ⟨C, hC⟩ := hK₁.exists_bound_of_continuousOn
      ((contMDiffOn_gramMat (m := m) g p i j).continuousOn.mono hK₁B)
    exact ⟨C, fun x hx => (le_of_eq (Real.norm_eq_abs _).symm).trans (hC x hx)⟩
  choose Cij hCij using hGb
  let Bg : ℝ := ∑ i, ∑ j, |Cij i j|
  have hBg0 : 0 ≤ Bg := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have hBg : ∀ x ∈ K₁, ∀ i j, |gramMat (m := m) g p x i j| ≤ Bg := by
    intro x hx i j
    refine (hCij i j x hx).trans ((le_abs_self _).trans ?_)
    refine (Finset.single_le_sum (f := fun j => |Cij i j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, |Cij i j|)
      (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ i)
  let r : ℝ := (Module.finrank ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ) : ℝ)
  have hquad : ∀ x ∈ K₁, ∀ (v : Fin (Module.finrank ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ)) → ℝ) (δ : ℝ),
      0 ≤ δ → (∀ i, |v i| ≤ δ) →
      metricExteriorInnerAt g x (∑ j, v j • frame (m := m) p j x)
        (∑ j, v j • frame (m := m) p j x) ≤ r * r * (δ * Bg * δ) := by
    intro x hx v δ hδ hv
    rw [mei_sum_frame_self]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc ∑ i, ∑ j, v i * (gramMat (m := m) g p x i j * v j) ≤ ∑ _i : Fin _, ∑ _j : Fin _,
          δ * Bg * δ := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          have h1 := le_abs_self (v i * (gramMat (m := m) g p x i j * v j))
          rw [abs_mul, abs_mul] at h1
          refine h1.trans ?_
          rw [← mul_assoc]
          exact mul_le_mul (mul_le_mul (hv i) (hBg x hx i j) (abs_nonneg _) hδ) (hv j)
            (abs_nonneg _) (mul_nonneg hδ hBg0)
      _ = r * r * (δ * Bg * δ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r]
          ring
  -- (1) the approximants are Cauchy in `L²`
  have hsub : ∀ n k x, (α n - α k) x = ∑ i, (c n i x - c k i x) • frame (m := m) p i x := by
    intro n k x
    rw [DifferentialForm.sub_apply, hαapp, hαapp, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  let V : ℝ := μ.real K₁
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hK₁fin : μ K₁ < ⊤ := hK₁.measure_lt_top
  have hind : ∀ e : ℝ, Integrable (K₁.indicator (fun _ => e)) μ := fun e =>
    (integrable_indicator_iff hK₁.measurableSet).mpr (integrableOn_const hK₁fin.ne)
  have hαC : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ x, metricExteriorInnerAt g x ((α n - α k) x) ((α n - α k) x) ∂μ ≤ ε := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (4 * (r * r * Bg) * V / ε)
    refine ⟨n₀, fun n hn k hk => ?_⟩
    let δ : ℝ := 2 / ((n₀ : ℝ) + 1)
    have hδ0 : 0 ≤ δ := by positivity
    have hcoef : ∀ i x, |c n i x - c k i x| ≤ δ := by
      intro i x
      have h1 := hcb n i x
      have h2 := hcb k i x
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      calc |c n i x - c k i x| = |(c n i x - b i x) - (c k i x - b i x)| := by ring_nf
        _ ≤ |c n i x - b i x| + |c k i x - b i x| := abs_sub _ _
        _ ≤ 1 / ((n₀ : ℝ) + 1) + 1 / ((n₀ : ℝ) + 1) := add_le_add (h1.trans hn') (h2.trans hk')
        _ = δ := by simp only [δ]; ring
    have hpt : ∀ x, metricExteriorInnerAt g x ((α n - α k) x) ((α n - α k) x) ≤
        K₁.indicator (fun _ => r * r * (δ * Bg * δ)) x := by
      intro x
      by_cases hx : x ∈ K₁
      · rw [indicator_of_mem hx, hsub]
        exact hquad x hx _ δ hδ0 (fun i => hcoef i x)
      · rw [indicator_of_notMem hx, DifferentialForm.sub_apply, hα0 n x hx, hα0 k x hx,
          smul_zero, add_zero, metricExteriorInnerAt_zero_left]
    refine (integral_mono_of_nonneg (Eventually.of_forall (fun x =>
      metricExteriorInnerAt_self_nonneg g x _)) (hind _) (Eventually.of_forall hpt)).trans ?_
    rw [integral_indicator_const _ hK₁.measurableSet, smul_eq_mul]
    have hδ2 : δ * Bg * δ = Bg * δ ^ 2 := by ring
    have hδsq : δ ^ 2 ≤ 4 / ((n₀ : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (n₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
      simp only [δ, div_pow]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hn₀' : 4 * (r * r * Bg) * V / ε < (n₀ : ℝ) + 1 := by linarith
    have hr0 : 0 ≤ r * r * Bg := mul_nonneg (mul_self_nonneg r) hBg0
    calc μ.real K₁ * (r * r * (δ * Bg * δ)) = V * (r * r * Bg) * δ ^ 2 := by
          rw [hδ2]; simp only [V]; ring
      _ ≤ V * (r * r * Bg) * (4 / ((n₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hδsq (mul_nonneg hV0 hr0)
      _ ≤ ε := by
          rw [div_lt_iff₀ hε] at hn₀'
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  -- (2) pairings with smooth forms converge
  let F : DifferentialForm 𝓘₄ U m → U → ℝ := fun ψ x =>
    ∑ i, b i x * metricExteriorInnerAt g x (frame (m := m) p i x) (ψ x)
  have hmeiψ : ∀ ψ : DifferentialForm 𝓘₄ U m, ∀ i,
      ContinuousOn (fun x => metricExteriorInnerAt g x (frame (m := m) p i x) (ψ x)) B := by
    intro ψ i
    refine (continuousOn_mei_frame g p ψ.contMDiff i).congr (fun x _ => ?_)
    exact metricExteriorInnerAt_symm g x _ _
  have hFcont : ∀ ψ : DifferentialForm 𝓘₄ U m, Continuous (F ψ) := by
    intro ψ
    refine continuous_finsetSum _ (fun i _ => ?_)
    refine continuous_mul_of_continuousOn_of_tsupport_subset hBo (hb i) (hmeiψ ψ i) ?_
    exact (tsupport_mul_subset_left (f := fun x => θ x) (g := a i)).trans
      (hθK₀.trans (hK₀K₁.trans hK₁B))
  have hFint : ∀ ψ : DifferentialForm 𝓘₄ U m, Integrable (F ψ) μ := by
    intro ψ
    refine (hFcont ψ).integrable_of_hasCompactSupport (HasCompactSupport.intro hK₀ (fun x hx => ?_))
    simp only [F, hb0 _ x hx, zero_mul, Finset.sum_const_zero]
  have hconv : ∀ ψ : DifferentialForm 𝓘₄ U m,
      Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x) (ψ x) ∂μ) atTop
        (𝓝 (∫ x, F ψ x ∂μ)) := by
    intro ψ
    have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K₁,
        ∑ i, |metricExteriorInnerAt g x (frame (m := m) p i x) (ψ x)| ≤ C := by
      obtain ⟨C, hC⟩ := hK₁.exists_bound_of_continuousOn
        ((continuousOn_finsetSum _ (fun i _ => (hmeiψ ψ i).abs)).mono hK₁B)
      refine ⟨|C|, abs_nonneg _, fun x hx => ?_⟩
      have h1 := hC x hx
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (le_abs_self C))
    obtain ⟨Cψ, hCψ0, hCψ⟩ := hbd
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => V * Cψ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (V * Cψ)
      rwa [mul_zero] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    have hint1 : Integrable (fun x => metricExteriorInnerAt g x (α n x) (ψ x)) μ :=
      integrable_mei_of_isCompact g (α n) ψ (hαc n)
    rw [← integral_sub hint1 (hFint ψ)]
    have hpt : ∀ x, ‖metricExteriorInnerAt g x (α n x) (ψ x) - F ψ x‖ ≤
        K₁.indicator (fun _ => Cψ * (1 / ((n : ℝ) + 1))) x := by
      intro x
      have hexp : metricExteriorInnerAt g x (α n x) (ψ x) - F ψ x =
          ∑ i, (c n i x - b i x) * metricExteriorInnerAt g x (frame (m := m) p i x) (ψ x) := by
        rw [hαapp, mei_sum_left']
        simp only [F, metricExteriorInnerAt_smul_left, ← Finset.sum_sub_distrib, sub_mul]
      rw [hexp, Real.norm_eq_abs]
      by_cases hx : x ∈ K₁
      · rw [indicator_of_mem hx]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i, |(c n i x - b i x) * metricExteriorInnerAt g x (frame (m := m) p i x) (ψ x)|
            ≤ ∑ i, 1 / ((n : ℝ) + 1) *
                |metricExteriorInnerAt g x (frame (m := m) p i x) (ψ x)| := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hcb n i x) (abs_nonneg _)
          _ = 1 / ((n : ℝ) + 1) *
                ∑ i, |metricExteriorInnerAt g x (frame (m := m) p i x) (ψ x)| := by
              rw [Finset.mul_sum]
          _ ≤ 1 / ((n : ℝ) + 1) * Cψ := mul_le_mul_of_nonneg_left (hCψ x hx) (by positivity)
          _ = Cψ * (1 / ((n : ℝ) + 1)) := mul_comm _ _
      · rw [indicator_of_notMem hx]
        have h0 : ∀ i, c n i x - b i x = 0 := fun i => by
          rw [hc0 n i x hx, hb0 i x (fun h => hx (hK₀K₁ h)), sub_zero]
        simp only [h0, zero_mul, Finset.sum_const_zero, abs_zero, le_refl]
    refine (norm_integral_le_of_norm_le (hind _) (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    rw [integral_indicator_const _ hK₁.measurableSet, smul_eq_mul]
    simp only [V]
    ring
  -- (3) `F` is the pairing with `w` on forms supported where `θ = 1`
  have hFw : ∀ ψ : DifferentialForm 𝓘₄ U m, closure {x | ψ x ≠ 0} ⊆ O₁ →
      ∀ x, F ψ x = metricExteriorInnerAt g x (w x) (ψ x) := by
    intro ψ hψ x
    by_cases hx0 : ψ x = 0
    · simp only [F, hx0]
      rw [metricExteriorInnerAt_symm g x _ 0, metricExteriorInnerAt_zero_left]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [metricExteriorInnerAt_symm g x _ 0, metricExteriorInnerAt_zero_left, mul_zero]
    · have hxO : x ∈ O₁ := hψ (subset_closure hx0)
      have hxB : x ∈ B := hK₁B (hK₀K₁ (hO₁K₀ hxO))
      have hθx : θ x = 1 := hO₁1 hxO
      conv_rhs => rw [← sum_crd_smul_frame p hxB (w x)]
      rw [mei_sum_left']
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [metricExteriorInnerAt_smul_left]
      simp only [b, a, hθx, one_mul]
  -- (4) the weak equation for the approximants
  have hweakα : ∀ ψ : DifferentialForm 𝓘₄ U m, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ O₁ →
      Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x) (Δ ψ x) ∂μ) atTop (𝓝 0) := by
    intro ψ hψc hψO
    have h := hconv (Δ ψ)
    have hval : ∫ x, F (Δ ψ) x ∂μ = 0 := by
      rw [show (fun x => F (Δ ψ) x) = fun x => metricExteriorInnerAt g x (w x) (Δ ψ x) from
        funext (hFw (Δ ψ) ((hsupp ψ).trans hψO))]
      exact hweak ψ hψc (hψO.trans (hO₁K₀.trans (hK₀K₁.trans hK₁Ω)))
    rwa [hval] at h
  -- (5) sequence-level regularity
  obtain ⟨U', hU'o, hpU', v, hv⟩ := hΔ O₁ hO₁o p hpO₁ α hαc hαC hweakα
  have hrep : ∀ φ : DifferentialForm 𝓘₄ U m, IsCompact (closure {x | φ x ≠ 0}) →
      closure {x | φ x ≠ 0} ⊆ U' ∩ O₁ →
      ∫ x, metricExteriorInnerAt g x (w x) (φ x) ∂μ =
        ∫ x, metricExteriorInnerAt g x (v x) (φ x) ∂μ := by
    intro φ hφc hφO
    have h1 := hv φ hφc (hφO.trans inter_subset_left)
    have h2 := hconv φ
    rw [show (fun x => F φ x) = fun x => metricExteriorInnerAt g x (w x) (φ x) from
      funext (hFw φ (hφO.trans inter_subset_right))] at h2
    exact tendsto_nhds_unique h2 h1
  -- (6) uniqueness of continuous representatives
  let O₂ : Set U := U' ∩ O₁
  have hO₂o : IsOpen O₂ := hU'o.inter hO₁o
  have hO₂K₁ : O₂ ⊆ K₁ := fun x hx => hK₀K₁ (hO₁K₀ hx.2)
  have hO₂B : O₂ ⊆ B := hO₂K₁.trans hK₁B
  have hO₂Ω : O₂ ⊆ Ω ∩ B := fun x hx => ⟨hK₁Ω (hO₂K₁ hx), hO₂B hx⟩
  have hzero : ∀ j, ∀ x ∈ O₂, metricExteriorInnerAt g x (w x) (frame (m := m) p j x) =
      metricExteriorInnerAt g x (v x) (frame (m := m) p j x) := by
    intro j
    have hcw : ContinuousOn (fun x => metricExteriorInnerAt g x (w x) (frame (m := m) p j x))
        (Ω ∩ B) := by
      have hs : ContinuousOn (fun x => ∑ i, a i x * gramMat (m := m) g p x j i) (Ω ∩ B) :=
        continuousOn_finsetSum Finset.univ (fun i _ => (ha i).mul
          ((contMDiffOn_gramMat (m := m) g p j i).continuousOn.mono inter_subset_right))
      refine hs.congr (fun x hx => ?_)
      rw [metricExteriorInnerAt_symm, mei_eq_sum_crd g p hx.2]
      rfl
    have hcv : ContinuousOn (fun x => metricExteriorInnerAt g x (v x) (frame (m := m) p j x)) B :=
      continuousOn_mei_frame g p v.contMDiff j
    let h : U → ℝ := fun x => metricExteriorInnerAt g x (w x) (frame (m := m) p j x) -
      metricExteriorInnerAt g x (v x) (frame (m := m) p j x)
    have hcont : ContinuousOn h O₂ := (hcw.mono hO₂Ω).sub (hcv.mono hO₂B)
    have hae : ∀ᵐ x ∂μ, x ∈ O₂ → h x = 0 := by
      refine hO₂o.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (I := 𝓘₄)
        (hcont.locallyIntegrableOn hO₂o.measurableSet) (fun ψ hψ hψc hψO => ?_)
      -- the test form `ψ • frameⱼ`
      let f := fun (i : Fin (Module.finrank ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ))) (x : U) =>
        if i = j then ψ x else 0
      have hf : ∀ i, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (f i) := fun i => by
        by_cases hij : i = j
        · simp only [f, hij, ite_true]
          exact hψ
        · simp only [f, hij, ite_false]
          exact contMDiff_const
      have hψ0 : ∀ x ∉ O₂, ψ x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun h => hx (hψO h))
      have hf0 : ∀ i, ∀ x ∉ K₁, f i x = 0 := fun i x hx => by
        simp only [f, hψ0 x (fun h => hx (hO₂K₁ h)), ite_self]
      let φ : DifferentialForm 𝓘₄ U m :=
        ⟨fun x => ∑ i, f i x • frame (m := m) p i x,
          contMDiff_frameSum p hK₁.isClosed hK₁B f hf hf0⟩
      have hφapp : ∀ x, φ x = ψ x • frame (m := m) p j x := fun x => by
        show ∑ i, f i x • frame (m := m) p i x = _
        simp only [f, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hφsupp : closure {x | φ x ≠ 0} ⊆ tsupport ψ := by
        refine closure_mono (fun x hx => ?_)
        intro h0
        exact hx (by rw [hφapp, h0, zero_smul])
      have hφc : IsCompact (closure {x | φ x ≠ 0}) :=
        hψc.of_isClosed_subset isClosed_closure hφsupp
      have h1 := hrep φ hφc (hφsupp.trans hψO)
      have hiw : Integrable (fun x => ψ x * metricExteriorInnerAt g x (w x)
          (frame (m := m) p j x)) μ :=
        (continuous_mul_of_continuousOn_of_tsupport_subset hO₂o hψ.continuous (hcw.mono hO₂Ω)
          hψO).integrable_of_hasCompactSupport (hψc.mul_right)
      have hiv : Integrable (fun x => ψ x * metricExteriorInnerAt g x (v x)
          (frame (m := m) p j x)) μ :=
        (continuous_mul_of_continuousOn_of_tsupport_subset hO₂o hψ.continuous (hcv.mono hO₂B)
          hψO).integrable_of_hasCompactSupport (hψc.mul_right)
      have hw' : ∫ x, metricExteriorInnerAt g x (w x) (φ x) ∂μ =
          ∫ x, ψ x * metricExteriorInnerAt g x (w x) (frame (m := m) p j x) ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun x => by
          show metricExteriorInnerAt g x (w x) (φ x) = _
          rw [hφapp, mei_smul_right]))
      have hv' : ∫ x, metricExteriorInnerAt g x (v x) (φ x) ∂μ =
          ∫ x, ψ x * metricExteriorInnerAt g x (v x) (frame (m := m) p j x) ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun x => by
          show metricExteriorInnerAt g x (v x) (φ x) = _
          rw [hφapp, mei_smul_right]))
      simp only [h, smul_eq_mul, mul_sub]
      rw [integral_sub hiw hiv, ← hw', ← hv', h1, sub_self]
    have heq : EqOn h 0 O₂ := by
      refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hO₂o hcont continuousOn_const
      rw [Filter.EventuallyEq, ae_restrict_iff' hO₂o.measurableSet]
      filter_upwards [hae] with x hx hxO
      exact hx hxO
    intro x hx
    have := heq hx
    simp only [h, Pi.zero_apply, sub_eq_zero] at this
    exact this
  refine ⟨O₂, hO₂o, ⟨hpU', hpO₁⟩, v, fun x hx => ?_⟩
  have hxB := hO₂B hx
  have hd : ∀ j, metricExteriorInnerAt g x (w x - v x) (frame (m := m) p j x) = 0 := fun j => by
    rw [mei_sub_left, hzero j x hx, sub_self]
  have hdd : metricExteriorInnerAt g x (w x - v x) (w x - v x) = 0 := by
    rw [mei_eq_sum_crd g p hxB]
    simp only [hd, mul_zero, Finset.sum_const_zero]
  exact sub_eq_zero.mp ((metricExteriorInnerAt_self_eq_zero g x _).mp hdd)

/-- **Weak ⇒ smooth from sequence-level regularity.** -/
theorem contMDiffOn_of_seqRegular (g : SmoothRiemannianMetric 𝓘₄ U)
    (Δ : DifferentialForm 𝓘₄ U m → DifferentialForm 𝓘₄ U m) (hΔ : SeqRegular g Δ)
    (hsupp : ∀ ψ, closure {x | Δ ψ x ≠ 0} ⊆ closure {x | ψ x ≠ 0})
    {Ω : Set U} (hΩ : IsOpen Ω) {w : ∀ x : U, TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ}
    (hw : ContinuousOn (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ))) Ω)
    (hweak : ∀ ψ : DifferentialForm 𝓘₄ U m, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      ∫ x, metricExteriorInnerAt g x (w x) (Δ ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g = 0) :
    ContMDiffOn 𝓘₄ (ModelWithCorners.prod 𝓘₄ 𝓘(ℝ, E4 [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ))) Ω := by
  intro p hp
  obtain ⟨O, hO, hpO, v, hv⟩ := exists_smooth_eq_of_seqRegular g Δ hΔ hsupp hΩ hw hweak hp
  have hev : (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ))) =ᶠ[𝓝 p]
      fun x => (⟨x, v x⟩ : TotalSpace (E4 [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ)) := by
    filter_upwards [hO.mem_nhds hpO] with x hx
    rw [hv x hx]
  exact ((v.contMDiff p).congr_of_eventuallyEq hev).contMDiffWithinAt

end Main

end EllReg

end IndexTheory
