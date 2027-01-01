import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularGauge.ModelLift
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Supported
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Descent

/-! A compactly supported correction of the genuine level and angle on a marked quotient neck. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A single supported diffeomorphism on the actual quotient cylinder realizes the prescribed
comparison on the central band. Only its finitely many observed first jets enter the tolerance. -/
theorem exists_supported_angular_correction {n : ℕ} {Q : RoundSphereQuotient V 3}
    {W : Q.Q → Euc n} (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W) (hi : Injective W)
    (hd : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 n) W q))
    {α l a b c d r β : ℝ} (hα : 0 < α) (hαl : α ≤ l) (hla : l < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (hdr : d < r) (hrβ : r ≤ β) :
    ∃ δ > 0, ∀ T : positiveRadius × Q.Q → positiveRadius × Q.Q,
      let f := T ∘ roundShellCover Q
      let k := fun x : V => ((f x).1.val,W (f x).2)
      let K := angularCartesianEncoding W
      let U := openCartesianAnnulus l r
      ContMDiffOn (𝓡 4) J ∞ f U →
      (∀ x ∈ U, (f x).1.val ∈ Icc α β ∧ dist (k x) (K x) < δ ∧
        ‖fderiv ℝ k x-fderiv ℝ K x‖ < δ) →
      ∃ G : (positiveRadius × Q.Q) ≃ₘ⟮J,J⟯ (positiveRadius × Q.Q),
        (∀ q ∈ roundShell Q b c, G q = T q) ∧
        ∀ q ∉ roundShell Q a d, G q = q := by
  have hl := hα.trans_le hαl
  have ha := hl.trans hla
  have hlr := ((hla.trans hab).trans_le hbc).trans (hcd.trans hdr)
  obtain ⟨C,hC,hcor⟩ := exists_equivariant_neck_correction ha.le hab hbc hcd
  let ε := (2*C)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by linarith)
  have hC₀ : 0 < C := by linarith
  have hCε : C*ε < 1 := by
    dsimp [ε]; rw [← div_eq_mul_inv]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  obtain ⟨δ,hδ,hsmall⟩ := exists_small_lift_of_observed_shell_jets hW hi hd hα hαl hlr hrβ hε
  refine ⟨δ,hδ,?_⟩
  intro T f k K U hf H
  obtain ⟨F,hF,hp,heq⟩ := hsmall f hf (fun γ x hx => by
    obtain ⟨g,hg⟩ := γ.property
    change T (roundShellCover Q (γ.val x)) = T (roundShellCover Q x)
    rw [← hg,roundShellCover_deck Q g (norm_pos_iff.mp (hl.trans hx.1))]) H
  have hU (x : V) (hx : ‖x‖ ∈ Icc a d) : x ∈ U := ⟨hla.trans_le hx.1,hx.2.trans_lt hdr⟩
  obtain ⟨D,hmid,hout,hDeq,_,_⟩ := hcor Q.ρ.range F ε hε.le hCε
    (fun x hx => ⟨hF.contDiffAt (U.isOpen.mem_nhds (hU x hx)),(hp x (hU x hx)).2.2⟩)
    (fun γ x hx => heq γ x (hU x hx))
  have h₀ : D 0 = 0 := hout 0 (fun h => ha.not_ge (by simpa only [norm_zero] using h.1))
  obtain ⟨G,hG⟩ := exists_punctured_quotient_diffeomorph Q D h₀ hDeq
  have rep (q : positiveRadius × Q.Q) : ∃ x : V, x ≠ 0 ∧ roundShellCover Q x = q := by
    obtain ⟨w,hw⟩ := Q.proj_surjective q.2
    refine ⟨q.1.val • w.val,?_,?_⟩
    · exact smul_ne_zero q.1.property.ne' (norm_ne_zero_iff.mp
        (by rw [norm_eq_of_mem_sphere]; norm_num))
    · rw [roundShellCover_smul_of_direction,hw]
  refine ⟨G,fun q hq => ?_,fun q hq => ?_⟩
  · obtain ⟨x,hx,rfl⟩ := rep q
    have hrad := roundShellCover_radius Q x hx
    have hxm : ‖x‖ ∈ Icc b c := hrad ▸ hq
    have hxu := hU x ⟨hab.le.trans hxm.1,hxm.2.trans hcd.le⟩
    exact ((hG x hx).trans (congrArg (roundShellCover Q) (hmid x hxm))).trans (hp x hxu).2.1
  · obtain ⟨x,hx,rfl⟩ := rep q
    have hrad := roundShellCover_radius Q x hx
    have hxo : ‖x‖ ∉ Icc a d := by
      change (roundShellCover Q x).1.val ∉ Icc a d at hq
      rwa [hrad] at hq
    rw [hG x hx,hout x hxo]

end DifferentialGeometry.FourManifold
