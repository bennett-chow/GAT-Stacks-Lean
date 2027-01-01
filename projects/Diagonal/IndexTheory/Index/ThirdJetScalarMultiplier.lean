import IndexTheory.Index.SecondJetScalarMultiplier
import IndexTheory.Index.ThirdMatrixProduct
import IndexTheory.Index.LocalWeightThirdJets

/-! Actual ordered third scalar product and L2 convergence. The eight rough
limits retain their order. Bounds on the fixed coefficient and its derivatives
are consequences of genuine smooth compact support, not supplied hypotheses. -/
noncomputable section
namespace IndexTheory.Index.ThirdJetScalarMultiplier
open MeasureTheory Filter Set FirstJetScalarMultiplier SecondJetScalarMultiplier
open ThirdMatrixProduct (directional orderedJets)
open scoped ENNReal Topology ContDiff
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The ordered eight-term scalar product expression, with v innermost. -/
def thirdProduct (r : E → ℝ) (v w t : E) (U : Fin 8 → E → V) : E → V := fun x =>
  directional t (directional w (directional v r)) x • U 0 x +
  directional w (directional v r) x • U 3 x +
  directional t (directional v r) x • U 2 x +
  directional v r x • U 6 x +
  directional t (directional w r) x • U 1 x +
  directional w r x • U 5 x + directional t r x • U 4 x + r x • U 7 x

private theorem dir_smooth {u : E → V} (hu : ContDiff ℝ ∞ u) (v : E) :
    ContDiff ℝ ∞ (directional v u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem second_add {u z : E → V} (hu : ContDiff ℝ ∞ u)
    (hz : ContDiff ℝ ∞ z) (v w : E) :
    directional w (directional v (fun x => u x + z x)) =
      fun x => directional w (directional v u) x + directional w (directional v z) x := by
  have h : directional v (fun x => u x + z x) =
      fun x => directional v u x + directional v z x := by
    funext x
    exact congrArg (fun T : E →L[ℝ] V => T v)
      (fderiv_fun_add (hu.differentiable (by simp) x) (hz.differentiable (by simp) x))
  rw [h]
  funext x
  exact congrArg (fun T : E →L[ℝ] V => T w)
    (fderiv_fun_add ((dir_smooth hu v).differentiable (by simp) x)
      ((dir_smooth hz v).differentiable (by simp) x))

/-- The literal third derivative contains all eight terms, without commuting
any derivative of the input. -/
theorem third_smul_rule {r : E → ℝ} {u : E → V}
    (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u) (v w t x : E) :
    directional t (directional w (directional v (fun y => r y • u y))) x =
      thirdProduct r v w t (orderedJets v w t u) x := by
  have he : directional v (fun y => r y • u y) =
      fun y => directional v r y • u y + r y • directional v u y := by
    funext y
    rw [directional, fderiv_fun_smul (hr.differentiable (by simp) y)
      (hu.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    exact add_comm _ _
  rw [he, second_add (u := fun y => directional v r y • u y)
    (z := fun y => r y • directional v u y)
    ((dir_smooth hr v).smul hu) (hr.smul (dir_smooth hu v)) w t]
  change fderiv ℝ (fun y => fderiv ℝ (fun z => directional v r z • u z) y w) x t +
    fderiv ℝ (fun y => fderiv ℝ (fun z => r z • directional v u z) y w) x t = _
  rw [second_smul_rule (dir_smooth hr v) hu w t,
    second_smul_rule hr (dir_smooth hu v) w t]
  simp [thirdProduct, orderedJets, directional, add_assoc]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- The actual ordered third derivative of a compact smooth coefficient is
essentially bounded for the same measure. -/
theorem memLp_top_third_multiplier {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v w t : E) :
    MemLp (directional t (directional w (directional v r))) ∞ μ :=
  memLp_top_second_multiplier μ (dir_smooth hr v) (hc.fderiv_apply ℝ v) w t

private theorem memLp_second_expression {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (w t : E)
    {u uw ut uwt : E → V} (hu : MemLp u 2 μ) (huw : MemLp uw 2 μ)
    (hut : MemLp ut 2 μ) (huwt : MemLp uwt 2 μ) :
    MemLp (fun x => directional t (directional w r) x • u x +
      directional w r x • ut x + directional t r x • uw x + r x • uwt x) 2 μ :=
  (((memLp_top_second_multiplier μ hr hc w t).smul (r := 2) hu).add
    ((memLp_top_directional_multiplier μ hr hc w).smul (r := 2) hut) |>.add
    ((memLp_top_directional_multiplier μ hr hc t).smul (r := 2) huw)).add
    (hr.continuous.memLp_top_of_hasCompactSupport hc μ |>.smul (r := 2) huwt)

/-- A fixed compact smooth scalar multiplier preserves actual third-jet
convergence from all eight original L2 limits of the same smooth family. -/
theorem tendsto_thirdJet_smul_eLpNorm {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hc : HasCompactSupport r) (v w t : E)
    {U : Fin 8 → E → V} (hU : ∀ i, MemLp (U i) 2 μ)
    {α : Type*} {l : Filter α} {s : α → E → V}
    (hs : ∀ᶠ n in l, ContDiff ℝ ∞ (s n) ∧
      ∀ i, MemLp (orderedJets v w t (s n) i) 2 μ)
    (hlim : ∀ i, Tendsto (fun n => eLpNorm (orderedJets v w t (s n) i - U i) 2 μ)
      l (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (directional t (directional w (directional v (fun x => r x • s n x))) -
        thirdProduct r v w t U) 2 μ) l (𝓝 0) := by
  have hdr := dir_smooth hr v
  have hdc := hc.fderiv_apply ℝ v
  have hA := tendsto_secondJet_smul_eLpNorm μ hdr hdc w t
    (hU 0) (hU 2) (hU 3) (hU 6)
    (hs.mono fun _ h => ⟨h.1,h.2 0,h.2 2,h.2 3,h.2 6⟩)
    (hlim 0) (hlim 2) (hlim 3) (hlim 6)
  have hB := tendsto_secondJet_smul_eLpNorm μ hr hc w t
    (hU 1) (hU 4) (hU 5) (hU 7)
    (hs.mono fun _ h => ⟨dir_smooth h.1 v,h.2 1,h.2 4,h.2 5,h.2 7⟩)
    (hlim 1) (hlim 4) (hlim 5) (hlim 7)
  have hmA := memLp_second_expression μ hdr hdc w t (hU 0) (hU 2) (hU 3) (hU 6)
  have hmB := memLp_second_expression μ hr hc w t (hU 1) (hU 4) (hU 5) (hU 7)
  have hmsA : ∀ᶠ n in l, MemLp
      (directional t (directional w (fun x => directional v r x • s n x))) 2 μ := by
    filter_upwards [hs] with n hn
    have h := memLp_second_expression μ hdr hdc w t
      (hn.2 0) (hn.2 2) (hn.2 3) (hn.2 6)
    exact MemLp.ae_eq (Eventually.of_forall fun x => (second_smul_rule hdr hn.1 w t x).symm) h
  have hmsB : ∀ᶠ n in l, MemLp
      (directional t (directional w (fun x => r x • directional v (s n) x))) 2 μ := by
    filter_upwards [hs] with n hn
    have h := memLp_second_expression μ hr hc w t
      (hn.2 1) (hn.2 4) (hn.2 5) (hn.2 7)
    exact MemLp.ae_eq (Eventually.of_forall fun x => (second_smul_rule hr (dir_smooth hn.1 v) w t x).symm) h
  have hh := tendsto_add_eLpNorm μ hmA hmB hmsA hmsB hA hB
  apply hh.congr'
  filter_upwards [hs] with n hn
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [third_smul_rule hr hn.1 v w t x]
  change fderiv ℝ (fun y => fderiv ℝ (fun z => directional v r z • s n z) y w) x t +
    fderiv ℝ (fun y => fderiv ℝ (fun z => r z • directional v (s n) z) y w) x t - _ = _
  rw [second_smul_rule hdr hn.1 w t x,
    second_smul_rule hr (dir_smooth hn.1 v) w t x]
  simp [thirdProduct, orderedJets, directional, add_assoc]

section Reciprocal
variable {d : ℕ} [FiniteDimensional ℝ V]
local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

private theorem weak_partial_unique (i : Fin d)
    (U A B : Lp V 2 (volume : Measure D))
    (hA : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (A x)) (fun x => L (U x)) Set.univ)
    (hB : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (B x)) (fun x => L (U x)) Set.univ) : A = B := by
  let b := Module.finBasis ℝ V
  let L (j : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
    (b.coord j).toContinuousLinearMap
  have hloc (j) (Z : Lp V 2 (volume : Measure D)) :
      LocallyIntegrable (fun x => L j (Z x)) (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ, Function.comp_def] using
      (HermitianSectionH1.clm_memLp (L j) (Lp.memLp Z)).locallyIntegrable (by norm_num)
  have hc (j) : (fun x => L j (A x)) =ᵐ[volume] fun x => L j (B x) := by
    simpa only [Measure.restrict_univ] using
      (hA (L j)).ae_eq isOpen_univ (hB (L j)) (hloc j A) (hloc j B)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hc] with x hx
  apply b.ext_elem
  intro j
  exact hx j

/-- The compact reciprocal recovers the actual third weak jet. Only equality
of the weighted VALUE is supplied: all derivative identities follow from the
actual weak chains and finite-dimensional weak-derivative uniqueness. -/
theorem inverseExtension_thirdJet_ae
    (U WU : Lp V 2 (volume : Measure D))
    (U1 WU1 : Fin d → Lp V 2 (volume : Measure D))
    (U2 WU2 : Fin d → Fin d → Lp V 2 (volume : Measure D))
    (U3 WU3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure D))
    (hU : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (U1 i x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (U2 i j x)) (fun x => L (U1 i x)) Set.univ)
    (hU2 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U3 i j k x)) (fun x => L (U2 i j x)) Set.univ)
    (hW : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (WU1 i x)) (fun x => L (WU x)) Set.univ)
    (hW1 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WU2 i j x)) (fun x => L (WU1 i x)) Set.univ)
    (hW2 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (WU3 i j k x)) (fun x => L (WU2 i j x)) Set.univ)
    {K Ω : Set D} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {weight : D → ℝ} (hw : ContDiffOn ℝ ∞ weight Ω)
    (hpos : ∀ x ∈ Ω, 0 < weight x)
    (hWU : (⇑WU : D → V) =ᵐ[volume] fun x => weight x • U x) :
    let r := CoefficientExtension.compactExtension hK hΩ hKΩ (fun x => (weight x)⁻¹)
    ∀ i j k, thirdProduct r (dirs i) (dirs j) (dirs k)
      ![⇑WU, ⇑(WU1 i), ⇑(WU1 j), ⇑(WU1 k), ⇑(WU2 i j),
        ⇑(WU2 i k), ⇑(WU2 j k), ⇑(WU3 i j k)] =ᵐ[volume] ⇑(U3 i j k) := by
  let r := CoefficientExtension.compactExtension hK hΩ hKΩ (fun x => (weight x)⁻¹)
  have hr : ContDiff ℝ ∞ r := CoefficientExtension.contDiff_compactExtension hK hΩ hKΩ
    (hw.inv fun x hx => (hpos x hx).ne')
  have hWs : ∀ᵐ x ∂volume, x ∉ K → WU x = 0 := by
    filter_upwards [hWU,hUs] with x he hs
    intro hx
    rw [he,hs hx,smul_zero]
  obtain ⟨R,R1,R2,R3,hReq,_,_,hR3eq,hRw,hR1w,hR2w,_,_,_,_⟩ :=
    LocalWeightThirdJets.exists_weighted_third_jets WU WU1 WU2 WU3 hW hW1 hW2
      hK hΩ hKΩ hWs hr.contDiffOn
  have hR : R = U := by
    apply Lp.ext
    filter_upwards [hReq,hWU,hUs] with x he hwx hs
    rw [he,hwx]
    by_cases hx : x ∈ K
    · change CoefficientExtension.compactExtension hK hΩ hKΩ
        (fun x => (weight x)⁻¹) x • (weight x • U x) = U x
      rw [(CoefficientExtension.compactExtension_eventuallyEq hK hΩ hKΩ
        (fun x => (weight x)⁻¹)).self_of_nhdsSet hx,
        smul_smul,inv_mul_cancel₀ (hpos x (hKΩ hx)).ne',one_smul]
    · rw [hs hx,smul_zero,smul_zero]
  have h1 (i) : R1 i = U1 i :=
    weak_partial_unique i U (R1 i) (U1 i) (by simpa only [hR] using hRw i) (hU i)
  have h2 (i j) : R2 i j = U2 i j :=
    weak_partial_unique j (U1 i) (R2 i j) (U2 i j)
      (by simpa only [h1 i] using hR1w i j) (hU1 i j)
  have h3 (i j k) : R3 i j k = U3 i j k :=
    weak_partial_unique k (U2 i j) (R3 i j k) (U3 i j k)
      (by simpa only [h2 i j] using hR2w i j k) (hU2 i j k)
  dsimp only
  intro i j k
  change thirdProduct r (dirs i) (dirs j) (dirs k)
    ![⇑WU, ⇑(WU1 i), ⇑(WU1 j), ⇑(WU1 k), ⇑(WU2 i j),
      ⇑(WU2 i k), ⇑(WU2 j k), ⇑(WU3 i j k)] =ᵐ[volume] ⇑(U3 i j k)
  filter_upwards [hR3eq i j k] with x hx
  rw [h3 i j k] at hx
  simpa [thirdProduct,directional] using hx.symm

/-- Reciprocal multiplication recovers convergence to the original actual third
weak jet from all eight weighted limits, using weak uniqueness rather than an
assumed inverse-derivative formula. -/
theorem tendsto_inverseExtension_thirdJet
    (U WU : Lp V 2 (volume : Measure D))
    (U1 WU1 : Fin d → Lp V 2 (volume : Measure D))
    (U2 WU2 : Fin d → Fin d → Lp V 2 (volume : Measure D))
    (U3 WU3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure D))
    (hU : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (U1 i x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (U2 i j x)) (fun x => L (U1 i x)) Set.univ)
    (hU2 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U3 i j k x)) (fun x => L (U2 i j x)) Set.univ)
    (hW : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (WU1 i x)) (fun x => L (WU x)) Set.univ)
    (hW1 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WU2 i j x)) (fun x => L (WU1 i x)) Set.univ)
    (hW2 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (WU3 i j k x)) (fun x => L (WU2 i j x)) Set.univ)
    {K Ω : Set D} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {weight : D → ℝ} (hw : ContDiffOn ℝ ∞ weight Ω)
    (hpos : ∀ x ∈ Ω, 0 < weight x)
    (hWU : (⇑WU : D → V) =ᵐ[volume] fun x => weight x • U x)
    (i j k : Fin d) {α : Type*} {l : Filter α} {s : α → D → V}
    (hs : ∀ᶠ n in l, ContDiff ℝ ∞ (s n) ∧
      ∀ p, MemLp (orderedJets (dirs i) (dirs j) (dirs k) (s n) p) 2 volume)
    (hlim : ∀ p, Tendsto (fun n => eLpNorm
      (orderedJets (dirs i) (dirs j) (dirs k) (s n) p -
        ![⇑WU, ⇑(WU1 i), ⇑(WU1 j), ⇑(WU1 k), ⇑(WU2 i j),
          ⇑(WU2 i k), ⇑(WU2 j k), ⇑(WU3 i j k)] p) 2 volume) l (𝓝 0)) :
    let r := CoefficientExtension.compactExtension hK hΩ hKΩ (fun x => (weight x)⁻¹)
    Tendsto (fun n => eLpNorm
      (directional (dirs k) (directional (dirs j) (directional (dirs i)
        (fun x => r x • s n x))) - ⇑(U3 i j k)) 2 volume) l (𝓝 0) := by
  let r := CoefficientExtension.compactExtension hK hΩ hKΩ (fun x => (weight x)⁻¹)
  have hr : ContDiff ℝ ∞ r := CoefficientExtension.contDiff_compactExtension hK hΩ hKΩ
    (hw.inv fun x hx => (hpos x hx).ne')
  have hc : HasCompactSupport r :=
    CoefficientExtension.hasCompactSupport_compactExtension hK hΩ hKΩ _
  let W : Fin 8 → D → V := ![⇑WU, ⇑(WU1 i), ⇑(WU1 j), ⇑(WU1 k),
    ⇑(WU2 i j), ⇑(WU2 i k), ⇑(WU2 j k), ⇑(WU3 i j k)]
  have hWmem : ∀ p, MemLp (W p) 2 volume := by
    intro p
    fin_cases p <;> exact Lp.memLp _
  have hh := tendsto_thirdJet_smul_eLpNorm volume hr hc (dirs i) (dirs j) (dirs k)
    hWmem hs hlim
  have he := inverseExtension_thirdJet_ae U WU U1 WU1 U2 WU2 U3 WU3
    hU hU1 hU2 hW hW1 hW2 hK hΩ hKΩ hUs hw hpos hWU i j k
  exact hh.congr fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub he)

end Reciprocal
end IndexTheory.Index.ThirdJetScalarMultiplier
