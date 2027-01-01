import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularGauge.Control
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularGauge.Mass

/-! Invert the angular observation for maps into a marked spherical quotient. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Close observed first jets give a smooth, deck-equivariant true lift, close to the identity
in value and derivative throughout the same regular shell. -/
theorem exists_small_lift_of_observed_shell_jets {n : ℕ} {Q : RoundSphereQuotient V 3}
    {W : Q.Q → Euc n} (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W) (hi : Injective W)
    (hd : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 n) W q))
    {α a b β ε : ℝ} (hα : 0 < α) (hαa : α ≤ a) (hab : a < b) (hbβ : b ≤ β) (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : V → positiveRadius × Q.Q,
      let U := openCartesianAnnulus a b
      let k := fun x : V => ((f x).1.val,W (f x).2)
      let K := angularCartesianEncoding W
      ContMDiffOn (𝓡 4) J ∞ f U →
      (∀ (γ : Q.ρ.range) x, x ∈ U → f (γ.val x) = f x) →
      (∀ x ∈ U, (f x).1.val ∈ Icc α β ∧ dist (k x) (K x) < δ ∧
        ‖fderiv ℝ k x-fderiv ℝ K x‖ < δ) →
      ∃ F : V → V, ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, F x ≠ 0 ∧ roundShellCover Q (F x) = f x ∧
        ‖F x-x‖ ≤ ε ∧ ‖fderiv ℝ F x-ContinuousLinearMap.id ℝ V‖ ≤ ε) ∧
        ∀ (γ : Q.ρ.range) x, x ∈ U → F (γ.val x) = γ.val (F x) := by
  let ha := hα.trans_le hαa
  obtain ⟨η,hη,θ,hθ,hjets⟩ := exists_angular_jet_tolerances hW hd (b := β) hα hε
  have hN : 0 < (Nat.card Q.Γ : ℝ) := by exact_mod_cast Nat.card_pos
  let r := min (min η ε) (a/(4*Nat.card Q.Γ))
  have hr : 0 < r := lt_min (lt_min hη hε) (div_pos ha (by positivity))
  have hrη : r ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hsep : 4 * r * Nat.card Q.Γ ≤ a := by
    have h := (le_div_iff₀ (by positivity : 0 < (4*(Nat.card Q.Γ:ℝ)))).mp
      (show r ≤ a/(4*Nat.card Q.Γ) from min_le_right _ _)
    linarith
  obtain ⟨d,hd₀,hvalue⟩ := exists_deck_distance_tolerance Q hW hi (b := β) hα hr
  refine ⟨min d θ,lt_min hd₀ hθ,?_⟩
  intro f U k K hf hdeck H
  let := simplyConnectedSpace_openCartesianAnnulus ha.le hab
  let z : U := Classical.choice inferInstance
  obtain ⟨w,hw⟩ := Q.proj_surjective (f z.val).2
  obtain ⟨L,hL,_,hπ⟩ := exists_smooth_roundShellCover_lift Q ha.le hab f hf z w hw
  have hsource (x : V) (hx : x ∈ U) : x ∈ coordinateCollar 4 α β :=
    ⟨hαa.trans hx.1.le,hx.2.le.trans hbβ⟩
  have htarget {x y : V} (hx : x ∈ U) (hy : y ≠ 0) (he : roundShellCover Q y = f x) :
      y ∈ coordinateCollar 4 α β := by
    change ‖y‖ ∈ Icc α β
    rw [← roundShellCover_radius Q y hy,he]
    exact (H x hx).1
  have enc {x y : V} (he : roundShellCover Q y = f x) : K y = k x := by
    change ((roundShellCover Q y).1.val,W (roundShellCover Q y).2) = _
    rw [he]
  obtain ⟨F,hF,hFp,hFe⟩ := exists_equivariant_small_shell_lift Q hsep hL
    (fun x hx => (hπ x hx).1) (fun x hx => by
      have hp := hπ x hx
      obtain ⟨γ,hγ⟩ := hvalue x (hsource x hx) (L x) (htarget hx hp.1 hp.2) (by
        change dist (K x) (K (L x)) < d
        rw [enc hp.2,dist_comm]; exact (H x hx).2.1.trans_le (min_le_left _ _))
      exact ⟨γ,(dist_comm (γ.val (L x)) x).trans_lt hγ⟩)
    (fun γ x hx => by
      have hx' : γ.val x ∈ U := by change ‖γ.val x‖ ∈ Ioo a b; rw [γ.val.norm_map]; exact hx
      rw [(hπ _ hx').2,(hπ _ hx).2,hdeck _ _ hx])
  refine ⟨F,hF,fun x hx => ?_,hFe⟩
  obtain ⟨hn,hp,hc⟩ := hFp x hx
  have he := hp.trans (hπ _ hx).2
  refine ⟨hn,he,by simpa only [dist_eq_norm] using hc.le.trans hrε,?_⟩
  apply hjets (hsource _ hx) (htarget hx hn he) (hc.trans_le hrη)
    ((hF.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))
  have hg : K ∘ F =ᶠ[𝓝 x] k := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy using enc ((hFp y hy).2.1.trans (hπ y hy).2)
  change ‖fderiv ℝ (K ∘ F) x - fderiv ℝ K x‖ ≤ θ
  rw [hg.fderiv_eq]
  exact ((H x hx).2.2.trans_le (min_le_right _ _)).le

end DifferentialGeometry.FourManifold
