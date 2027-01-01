import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularTransport.Ambient
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularTransport.Readout

/-! The scalar comparison on a true moving target yields a single ambient correction. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {Q : RoundSphereQuotient V 3} {W : Q.Q → Euc n}


/-- Smooth scalar tests for mass, radial height and angular position. -/
def angularBodyTest (W : Q.Q → Euc n) : Option (Option (Fin n)) → positiveRadius × Q.Q → ℝ
  | none => angularMassObservation Q
  | some j => angularObservationRow W j

theorem angularBodyTest_smooth (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W) (i : Option (Option (Fin n))) :
    ContMDiff J 𝓘(ℝ) ∞ (angularBodyTest W i) := by
  cases i with
  | none => exact angularMassObservation_smooth Q
  | some j => exact angularObservationRow_smooth hW j

theorem angularBodyTest_support (W : Q.Q → Euc n) (i : Option (Option (Fin n))) :
    support (angularBodyTest W i) ⊆ roundShell Q 1 (15 / 8) := by
  cases i with
  | none => exact angularMassObservation_support Q
  | some j => exact angularObservationRow_support W j

private theorem observedRow_of_middle (j : Option (Fin n)) {q : positiveRadius × Q.Q}
    (h : q ∈ roundShell Q (9 / 8) (7 / 4)) :
    angularObservationRow W j q = angularScalarProjection j (q.1.val,W q.2) := by
  cases j <;> simp only [angularObservationRow,angularObservationCutoff_middle h,one_mul] <;> rfl

/-- Apply a genuine ambient diffeomorphism to align the image of a body comparison on the
central quotient collar. Its support lies within the original embedded marked shell. -/
theorem exists_ambient_angular_alignment (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W) (hi : Injective W)
    (hd : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 n) W q)) {l a b c d r : ℝ}
    (hl : 11 / 8 ≤ l) (hla : l < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hdr : d < r) (hr : r ≤ 13 / 8) :
    ∃ γ > 0, ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace V M] [T2Space M]
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (C : positiveRadius × Q.Q → M), roundShell Q a d ⊆ e.source →
      let U := openCartesianAnnulus l r
      let X := C ∘ roundShellCover Q
      let E (j : Option (Option (Fin n))) (x : V) := shellObservation e (angularBodyTest W j)
        (X x) - angularBodyTest W j (roundShellCover Q x)
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ X U →
      (∀ j x, x ∈ U → |E j x| < γ ∧ ‖fderiv ℝ (E j) x‖ < γ) →
      ∃ D : M ≃ₘ⟮𝓡 4,𝓡 4⟯ M, (∀ q ∈ roundShell Q b c, D (C q) = e q) ∧
        ∀ x ∉ e '' roundShell Q a d, D x = x := by
  obtain ⟨δ,hδ,hcorr⟩ := exists_supported_angular_correction hW hi hd
    (by norm_num : (0:ℝ) < 9/8) (by linarith : 9/8 ≤ l) hla hab hbc hcd hdr
    (by linarith : r ≤ 7/4)
  let γ := min (1/32) (δ/(2*(n+1)))
  have hγ : 0 < γ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hsmall : (n+1:ℝ)*γ < δ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*((n:ℝ)+1))).mp
      (show γ ≤ δ/(2*(n+1)) from min_le_right _ _)
    nlinarith
  refine ⟨γ,hγ,?_⟩
  intro M _ _ _ e C hs U X E hX hE
  let π := roundShellCover Q
  let T := e.symm ∘ C
  let f := T ∘ π
  let k (x : V) := ((f x).1.val,W (f x).2)
  let K := angularCartesianEncoding W
  have hl' : 0 < l := by linarith
  have hrad (x : V) (hx : x ∈ U) : (π x).1.val ∈ Icc (11/8:ℝ) (13/8) := by
    rw [show (π x).1.val = ‖x‖ from roundShellCover_radius Q x (norm_pos_iff.mp (hl'.trans hx.1))]
    exact ⟨hl.trans hx.1.le,hx.2.le.trans hr⟩
  have hπm (x : V) (hx : x ∈ U) : π x ∈ roundShell Q (9/8) (7/4) :=
    ⟨by linarith [(hrad x hx).1],by linarith [(hrad x hx).2]⟩
  have hcap (x : V) (hx : x ∈ U) : X x ∈ e.target ∧ f x ∈ roundShell Q (9/8) (7/4) := by
    apply shellObservation_mem_middle_of_mass e W (hrad x hx)
    · have hm := (hE none x hx).1.trans_le (min_le_left _ _)
      change |shellObservation e (angularMassObservation Q) (X x)-angularObservationCutoff
        (π x).1.val| < 1/32 at hm
      rwa [angularObservationCutoff_middle (hπm x hx)] at hm
    · have hh := (hE (some none) x hx).1.trans_le (min_le_left _ _)
      change |shellObservation e (angularObservationRow W none) (X x) -
        angularObservationCutoff (π x).1.val * (π x).1.val| < 1/32 at hh
      rwa [angularObservationCutoff_middle (hπm x hx),one_mul] at hh
  have hf : ContMDiffOn (𝓡 4) J ∞ f U := fun x hx =>
    ((e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds (hcap x hx).1)).comp x
      (hX.contMDiffAt (U.isOpen.mem_nhds hx))).contMDiffWithinAt
  have hk : ContDiffOn ℝ ∞ k U := by
    have h₁ : ContMDiff J 𝓘(ℝ) ∞ (fun p : positiveRadius × Q.Q => p.1.val) :=
      contMDiff_subtype_val.comp contMDiff_fst
    exact (h₁.comp_contMDiffOn hf).contDiffOn.prodMk (((hW.comp contMDiff_snd).comp_contMDiffOn
      hf).contDiffOn)
  have hK := (angularCartesianEncoding_smooth hW).mono
    (show (U : Set V) ⊆ puncturedFourSpace from fun _ hx => norm_pos_iff.mp (hl'.trans hx.1))
  let err (x : V) := k x-K x
  have hrow (j : Option (Fin n)) (x : V) (hx : x ∈ U) : E (some j) x = angularScalarProjection j
      (err x) := by
    change shellObservation e (angularObservationRow W j) (X x)-angularObservationRow W j (π x) = _
    rw [shellObservation,indicator_of_mem (hcap x hx).1,comp_apply]
    change angularObservationRow W j (f x)-angularObservationRow W j (π x) = _
    rw [observedRow_of_middle j (hcap x hx).2,observedRow_of_middle j (hπm x hx)]
    exact ((angularScalarProjection j).map_sub _ _).symm
  obtain ⟨G,hmid,hout⟩ := hcorr T hf (fun x hx => by
    refine ⟨(hcap _ hx).2,?_,?_⟩
    · rw [dist_eq_norm]
      exact (norm_le_of_angular_projections _ hγ.le (fun i => (hrow i x hx) ▸
        (hE (some i) x hx).1.le)).trans_lt hsmall
    · have hkd := (hk.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
      have hKd := (hK.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
      have hj := norm_derivative_le_of_angular_projections (hkd.sub hKd) hγ.le (fun i => by
        have he : E (some i) =ᶠ[𝓝 x] angularScalarProjection i ∘ err := by
          filter_upwards [U.isOpen.mem_nhds hx] with y hy using hrow i y hy
        change ‖fderiv ℝ (angularScalarProjection i ∘ err) x‖ ≤ γ
        rw [← he.fderiv_eq]
        exact (hE _ x hx).2.le)
      rw [fderiv_sub hkd hKd] at hj
      exact hj.trans_lt hsmall)
  obtain ⟨D,hD,houtside⟩ := exists_ambient_shell_conjugate e G (by linarith) hs hout
  refine ⟨D.symm,fun q hq => ?_,fun x hx =>
    D.injective ((D.apply_symm_apply x).trans (houtside x hx).symm)⟩
  obtain ⟨w,hw⟩ := Q.proj_surjective q.2
  let z := q.1.val • w.val
  have he : π z = q := by
    change roundShellCover Q (q.1.val • w.val) = q
    rw [roundShellCover_smul_of_direction,hw]
  have hz : z ∈ U := by
    have hnorm : ‖z‖ = q.1.val := by
      simp only [z,norm_smul,Real.norm_of_nonneg q.1.property.le,norm_eq_of_mem_sphere w,mul_one]
    change ‖z‖ ∈ Ioo l r
    rw [hnorm]
    exact ⟨(hla.trans hab).trans_le hq.1,hq.2.trans_lt (hcd.trans hdr)⟩
  have hx : C q ∈ e.target := by
    have h := (hcap z hz).1
    change C (π z) ∈ e.target at h
    rwa [he] at h
  apply D.injective
  change D (D.symm (C q)) = D (e q)
  rw [D.apply_symm_apply,hD q (hs ⟨hab.le.trans hq.1,hq.2.trans hcd.le⟩),hmid q hq]
  exact (e.right_inv hx).symm

end DifferentialGeometry.FourManifold
