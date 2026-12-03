import OMAStatements.S_mo_511701

namespace OMA.TripodCounterexample

open Filter Set OMA.S_mo_511701
open scoped ENNReal NNReal Topology

universe u

/-- Three diagonals in the plane with the maximum product metric. -/
def ray (i : Fin 3) (r : ℝ) : ℝ × ℝ :=
  if i = 0 then (r, r) else if i = 1 then (-r, r) else (-r, -r)

def tripodSet : Set (ℝ × ℝ) :=
  ⋃ i : Fin 3, range (fun r : unitInterval => ray i r)

abbrev Tripod := ULift.{u} ↥tripodSet

theorem tripod_compact : IsCompact tripodSet := by
  apply isCompact_iUnion
  intro i
  apply isCompact_range
  fin_cases i <;> norm_num [ray] <;> (first | fun_prop | constructor <;> fun_prop)

def armPoint (i : Fin 3) (r : unitInterval) : Tripod :=
  ⟨⟨ray i r, mem_iUnion.mpr ⟨i, r, rfl⟩⟩⟩

theorem exists_armPoint (x : Tripod) : ∃ (i : Fin 3) (r : unitInterval), armPoint i r = x := by
  obtain ⟨i, r, hr⟩ := mem_iUnion.mp x.down.property
  exact ⟨i, r, congrArg ULift.up (Subtype.ext hr)⟩

theorem armPoint_zero (i j : Fin 3) : armPoint i 0 = armPoint j 0 := by
  apply congrArg ULift.up
  apply Subtype.ext
  change ray i 0 = ray j 0
  fin_cases i <;> fin_cases j <;> norm_num [ray]

theorem dist_armPoint (i j : Fin 3) (a b : unitInterval) :
    dist (armPoint i a) (armPoint j b) =
      if i = j then |(a : ℝ) - b| else (a : ℝ) + b := by
  have ha : (0 : ℝ) ≤ a := a.property.1
  have hb : (0 : ℝ) ≤ b := b.property.1
  have hab : (0 : ℝ) ≤ (a : ℝ) + b := add_nonneg ha hb
  have hdom : |(a : ℝ) - b| ≤ (a : ℝ) + b := abs_le.mpr ⟨by linarith, by linarith⟩
  have hneg : -(a : ℝ) - (b : ℝ) = -((a : ℝ) + b) := by ring
  have habs : |-(b : ℝ) + -(a : ℝ)| = (a : ℝ) + b := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hboth : -(a : ℝ) - -(b : ℝ) = -((a : ℝ) - b) := by ring
  change dist (ray i a) (ray j b) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [ray, Prod.dist_eq, Real.dist_eq, sub_neg_eq_add, hneg, habs, hboth,
      abs_of_nonneg hab, max_eq_left hdom, max_eq_right hdom]

abbrev SignedInterval := ↥(Icc (-1 : ℝ) 1)

/-- The two arms form an isometric copy of an interval. -/
noncomputable def arc (i j : Fin 3) (s : SignedInterval) : Tripod :=
  if h : 0 ≤ (s : ℝ) then armPoint i ⟨s, h, s.property.2⟩
  else armPoint j ⟨-(s : ℝ), by linarith, by linarith [s.property.1]⟩

theorem arc_isometry {i j : Fin 3} (hij : i ≠ j) : Isometry (arc i j) := by
  apply Isometry.of_dist_eq
  intro s t
  change dist (arc i j s) (arc i j t) = |(s : ℝ) - (t : ℝ)|
  by_cases hs : 0 ≤ (s : ℝ) <;> by_cases ht : 0 ≤ (t : ℝ)
  · simp [arc, hs, ht, dist_armPoint]
  · simp [arc, hs, ht, dist_armPoint, hij, abs_of_nonneg (by linarith : 0 ≤ (s : ℝ) - t)]
    ring
  · simp [arc, hs, ht, dist_armPoint, Ne.symm hij, abs_of_nonpos (by linarith : (s : ℝ) - t ≤ 0)]
    ring
  · simp [arc, hs, ht, dist_armPoint]
    rw [show -(s : ℝ) + (t : ℝ) = -((s : ℝ) - t) by ring, abs_neg]

theorem arc_pos (i j : Fin 3) (a : unitInterval) :
    arc i j ⟨a, by linarith [a.property.1], a.property.2⟩ = armPoint i a := by
  simp [arc, a.property.1]

theorem arc_neg (i j : Fin 3) (a : unitInterval) :
    arc i j ⟨-(a : ℝ), by linarith [a.property.2], by linarith [a.property.1]⟩ = armPoint j a := by
  by_cases h : (a : ℝ) = 0
  · have ha : a = 0 := Subtype.ext h
    subst a
    simpa [arc] using armPoint_zero i j
  · have hlt : (0 : ℝ) < a := lt_of_le_of_ne a.property.1 (Ne.symm h)
    simp [arc, not_le.mpr (by linarith : -(a : ℝ) < 0)]

theorem unitInterval_variation : eVariationOn (id : unitInterval → unitInterval) univ = 1 := by
  have hm : MonotoneOn (fun x : unitInterval => (x : ℝ)) univ := by
    intro a ha b hb h
    exact h
  have h := hm.eVariationOn_eq (a := 0) (b := 1) (by simp) (by simp)
  rw [← unitInterval.univ_eq_Icc, inter_self] at h
  have heq : eVariationOn (id : unitInterval → unitInterval) univ =
      eVariationOn (fun x : unitInterval => (x : ℝ)) univ := by
    rfl
  rw [heq, h]
  simp

theorem length_along_arc (f : SignedInterval → Tripod) (hf : Isometry f)
    (a b : SignedInterval) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ γ : Path (f a) (f b), eVariationOn (fun t : unitInterval => γ t) univ <
      edist (f a) (f b) + ε := by
  let g (t : unitInterval) : SignedInterval :=
    ⟨(a : ℝ) + (t : ℝ) * ((b : ℝ) - a), by
      constructor <;> nlinarith [a.property.1, a.property.2, b.property.1, b.property.2,
        t.property.1, t.property.2, mul_nonneg t.property.1 (sub_nonneg.mpr b.property.1),
        mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr a.property.1),
        mul_nonneg t.property.1 (sub_nonneg.mpr b.property.2),
        mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr a.property.2)]⟩
  let K : ℝ≥0 := Real.toNNReal |(b : ℝ) - a|
  have hK : (K : ℝ) = |(b : ℝ) - a| := Real.coe_toNNReal _ (abs_nonneg _)
  have hg : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    change |((a : ℝ) + (s : ℝ) * ((b : ℝ) - a)) -
      ((a : ℝ) + (t : ℝ) * ((b : ℝ) - a))| ≤ (K : ℝ) * |(s : ℝ) - t|
    rw [hK, show ((a : ℝ) + (s : ℝ) * ((b : ℝ) - a)) -
      ((a : ℝ) + (t : ℝ) * ((b : ℝ) - a)) = ((b : ℝ) - a) * ((s : ℝ) - t) by ring,
      abs_mul]
  have hfg : LipschitzWith K (f ∘ g) := by simpa using hf.lipschitz.comp hg
  let γ : Path (f a) (f b) :=
    ⟨⟨f ∘ g, hfg.continuous⟩, by simp [g], by
      apply congrArg f
      apply Subtype.ext
      simp [g]⟩
  refine ⟨γ, ?_⟩
  change eVariationOn (f ∘ g) univ < edist (f a) (f b) + (ε : ℝ≥0∞)
  have hvar := hfg.lipschitzOnWith.comp_eVariationOn_le
    (g := id) (s := (univ : Set unitInterval)) (t := univ) (by simp [MapsTo])
  rw [Function.comp_id, unitInterval_variation, mul_one] at hvar
  have hk' : (K : ℝ≥0∞) = edist (f a) (f b) := by
    rw [hf.edist_eq, edist_dist]
    change (K : ℝ≥0∞) = ENNReal.ofReal |(a : ℝ) - b|
    rw [abs_sub_comm]
    rfl
  rw [hk'] at hvar
  exact hvar.trans_lt (ENNReal.lt_add_right (by simp) (by exact_mod_cast hε.ne'))

theorem tripod_length : IsLengthMetric Tripod := by
  intro x y ε hε
  obtain ⟨i, a, rfl⟩ := exists_armPoint x
  obtain ⟨j, b, rfl⟩ := exists_armPoint y
  by_cases hij : i = j
  · subst j
    have hex : ∃ j : Fin 3, i ≠ j := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨j, hij⟩ := hex
    simpa only [arc_pos, Path.cast_coe] using length_along_arc (arc i j) (arc_isometry hij)
      ⟨a, by linarith [a.property.1], a.property.2⟩
      ⟨b, by linarith [b.property.1], b.property.2⟩ ε hε
  · simpa only [arc_pos, arc_neg, Path.cast_coe] using length_along_arc (arc i j) (arc_isometry hij)
      ⟨a, by linarith [a.property.1], a.property.2⟩
      ⟨-(b : ℝ), by linarith [b.property.2], by linarith [b.property.1]⟩ ε hε

noncomputable def armIndex (x : Tripod) : Fin 3 := Classical.choose (exists_armPoint x)

noncomputable def radius (x : Tripod) : unitInterval :=
  Classical.choose (Classical.choose_spec (exists_armPoint x))

theorem arm_coordinates (x : Tripod) : armPoint (armIndex x) (radius x) = x :=
  Classical.choose_spec (Classical.choose_spec (exists_armPoint x))

theorem dist_coordinates (x y : Tripod) :
    dist x y = if armIndex x = armIndex y then |(radius x : ℝ) - radius y|
      else (radius x : ℝ) + radius y := by
  calc
    dist x y = dist (armPoint (armIndex x) (radius x)) (armPoint (armIndex y) (radius y)) := by
      rw [arm_coordinates, arm_coordinates]
    _ = _ := dist_armPoint _ _ _ _

theorem dist_center (i : Fin 3) (x : Tripod) : dist (armPoint i 0) x = radius x := by
  calc
    dist (armPoint i 0) x = dist (armPoint i 0) (armPoint (armIndex x) (radius x)) := by
      rw [arm_coordinates]
    _ = _ := by
      rw [dist_armPoint]
      split <;> simp [(radius x).property.1]

noncomputable def lineDirection (a : ℝ) : Fin 3 := if 0 ≤ a then 0 else 1

theorem distance_by_direction (a b : ℝ) :
    |a - b| = if lineDirection a = lineDirection b then abs (|a| - |b|) else |a| + |b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [lineDirection, ha, hb, abs_of_nonneg]
  · simp [lineDirection, ha, hb, abs_of_nonneg ha, abs_of_nonpos (by linarith : b ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    ring
  · simp [lineDirection, ha, hb, abs_of_nonpos (by linarith : a ≤ 0), abs_of_nonneg hb,
      abs_of_nonpos (by linarith : a - b ≤ 0)]
    ring
  · simp [lineDirection, ha, hb, abs_of_nonpos (by linarith : a ≤ 0),
      abs_of_nonpos (by linarith : b ≤ 0)]
    rw [show -a + b = -(a - b) by ring, abs_neg]

/-- Near a fixed point, equal directions give a difference of radii and
distinct directions give a sum of radii. -/
theorem local_directions (p : Tripod) : ∃ ρ > (0 : ℝ), ∃ direction : Tripod → Fin 3,
    ∀ x ∈ Metric.ball p ρ, ∀ y ∈ Metric.ball p ρ,
      dist x y = if direction x = direction y then |dist p x - dist p y|
        else dist p x + dist p y := by
  obtain ⟨i, a, rfl⟩ := exists_armPoint p
  by_cases ha : (a : ℝ) = 0
  · have ha' : a = 0 := Subtype.ext ha
    subst a
    refine ⟨1, by norm_num, armIndex, fun x _ y _ => ?_⟩
    rw [dist_center, dist_center, dist_coordinates]
  · have apos : (0 : ℝ) < a := lt_of_le_of_ne a.property.1 (Ne.symm ha)
    have same_arm (x : Tripod) (hx : x ∈ Metric.ball (armPoint i a) (a : ℝ)) : armIndex x = i := by
      have hlt : dist (armPoint i a) x < (a : ℝ) := by simpa [Metric.mem_ball, dist_comm] using hx
      have heq : dist (armPoint i a) x = if i = armIndex x then |(a : ℝ) - radius x|
            else (a : ℝ) + radius x := by
        calc
          _ = dist (armPoint i a) (armPoint (armIndex x) (radius x)) := by rw [arm_coordinates]
          _ = _ := dist_armPoint _ _ _ _
      by_contra hne
      rw [heq, if_neg (Ne.symm hne)] at hlt
      linarith [(radius x).property.1]
    have centered (x : Tripod) (hx : armIndex x = i) :
        dist (armPoint i a) x = |(radius x : ℝ) - a| := by
      calc
        _ = dist (armPoint i a) (armPoint (armIndex x) (radius x)) := by rw [arm_coordinates]
        _ = _ := by simp [dist_armPoint, hx, abs_sub_comm]
    refine ⟨a, apos, fun x => lineDirection ((radius x : ℝ) - a), fun x hx y hy => ?_⟩
    rw [centered x (same_arm x hx), centered y (same_arm y hy), dist_coordinates,
      same_arm x hx, same_arm y hy, if_pos rfl]
    have heq : (radius x : ℝ) - radius y = ((radius x : ℝ) - a) - ((radius y : ℝ) - a) := by ring
    conv_lhs => rw [heq]
    exact distance_by_direction _ _

theorem angle_of_difference {X : Type*} [MetricSpace X] (p x y : X) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx : dist p x = s) (hy : dist p y = t)
    (hxy : dist x y = |s-t|) : comparisonAngle 0 p x y = 0 := by
  have h : (s^2 + t^2 - |s-t|^2) / (2*s*t) = 1 := by
    rw [sq_abs]
    apply (div_eq_iff (by positivity : 2*s*t ≠ 0)).mpr
    ring
  simpa [comparisonAngle, hx, hy, hxy] using congrArg Real.arccos h

theorem angle_of_sum {X : Type*} [MetricSpace X] (p x y : X) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx : dist p x = s) (hy : dist p y = t)
    (hxy : dist x y = s+t) : comparisonAngle 0 p x y = Real.pi := by
  have h : (s^2 + t^2 - (s+t)^2) / (2*s*t) = -1 := by
    apply (div_eq_iff (by positivity : 2*s*t ≠ 0)).mpr
    ring
  simpa [comparisonAngle, hx, hy, hxy] using congrArg Real.arccos h

theorem segment_radius {X : Type*} [MetricSpace X] {p : X} (g : Segment p)
    {s : ℝ} (hs : 0 ≤ s) (hsl : s ≤ g.length) : dist p (g.point s) = s := by
  calc
    _ = dist (g.point 0) (g.point s) := congrArg (fun q => dist q (g.point s)) g.start.symm
    _ = |(0 : ℝ) - s| := g.distance_eq 0 ⟨le_rfl, g.length_pos.le⟩ s ⟨hs, hsl⟩
    _ = _ := by simp [abs_of_nonneg hs]

theorem tripod_hinge : PointwiseHingeComparison Tripod 0 := by
  intro p g h
  obtain ⟨ρ, hρ, direction, hdir⟩ := local_directions p
  let δ := min ρ (min g.length h.length)
  have δpos : 0 < δ := lt_min hρ (lt_min g.length_pos h.length_pos)
  have δρ : δ ≤ ρ := min_le_left _ _
  have δg : δ ≤ g.length := (min_le_right _ _).trans (min_le_left _ _)
  have δh : δ ≤ h.length := (min_le_right _ _).trans (min_le_right _ _)
  let m := δ / 2
  have hm : m ∈ Ioo 0 δ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have in_ball (k : Segment p) (hk : δ ≤ k.length) {s : ℝ} (hs : s ∈ Ioo 0 δ) :
      k.point s ∈ Metric.ball p ρ := by
    rw [Metric.mem_ball, dist_comm, segment_radius k hs.1.le (hs.2.le.trans hk)]
    exact hs.2.trans_le δρ
  have same_direction (k : Segment p) (hk : δ ≤ k.length) {s : ℝ} (hs : s ∈ Ioo 0 δ) :
      direction (k.point s) = direction (k.point m) := by
    by_contra hne
    have hd := hdir (k.point s) (in_ball k hk hs) (k.point m) (in_ball k hk hm)
    rw [if_neg hne, segment_radius k hs.1.le (hs.2.le.trans hk),
      segment_radius k hm.1.le (hm.2.le.trans hk),
      k.distance_eq s ⟨hs.1.le, hs.2.le.trans hk⟩ m ⟨hm.1.le, hm.2.le.trans hk⟩] at hd
    rcases le_total s m with hsm | hms
    · rw [abs_of_nonpos (sub_nonpos.mpr hsm)] at hd
      linarith [hs.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr hms)] at hd
      linarith [hm.1]
  let θ : ℝ := if direction (g.point m) = direction (h.point m) then 0 else Real.pi
  have constant_angle {s t : ℝ} (hs : s ∈ Ioo 0 δ) (ht : t ∈ Ioo 0 δ) :
      comparisonAngle 0 p (g.point s) (h.point t) = θ := by
    have hg := segment_radius g hs.1.le (hs.2.le.trans δg)
    have hh := segment_radius h ht.1.le (ht.2.le.trans δh)
    have hxy := hdir (g.point s) (in_ball g δg hs) (h.point t) (in_ball h δh ht)
    rw [hg, hh, same_direction g δg hs, same_direction h δh ht] at hxy
    by_cases hEq : direction (g.point m) = direction (h.point m)
    · rw [if_pos hEq] at hxy
      simpa [θ, hEq] using angle_of_difference p (g.point s) (h.point t) hs.1 ht.1 hg hh hxy
    · rw [if_neg hEq] at hxy
      simpa [θ, hEq] using angle_of_sum p (g.point s) (h.point t) hs.1 ht.1 hg hh hxy
  refine ⟨θ, δ, ?_, δpos, δg, δh, ?_⟩
  · let domain : Set (ℝ × ℝ) := Ioc 0 g.length ×ˢ Ioc 0 h.length
    change Tendsto (fun st : ℝ × ℝ => comparisonAngle 0 p (g.point st.1) (h.point st.2))
      (nhdsWithin (0, 0) domain) (nhds θ)
    have hball : Metric.ball ((0, 0) : ℝ × ℝ) δ ∈ nhdsWithin (0, 0) domain :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ δpos)
    have heq : (fun st : ℝ × ℝ => comparisonAngle 0 p (g.point st.1) (h.point st.2))
        =ᶠ[nhdsWithin (0, 0) domain] (fun _ => θ) := by
      filter_upwards [hball, self_mem_nhdsWithin] with st hb hd
      have hb' : max |st.1| |st.2| < δ := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hb
      have hs : 0 < st.1 := hd.1.1
      have ht : 0 < st.2 := hd.2.1
      exact constant_angle
        ⟨hs, by simpa [abs_of_pos hs] using (le_max_left |st.1| |st.2|).trans_lt hb'⟩
        ⟨ht, by simpa [abs_of_pos ht] using (le_max_right |st.1| |st.2|).trans_lt hb'⟩
    exact tendsto_const_nhds.congr' heq.symm
  · intro s hs t ht
    have hg := segment_radius g hs.1.le (hs.2.le.trans δg)
    have hh := segment_radius h ht.1.le (ht.2.le.trans δh)
    refine ⟨⟨?_, ?_, by norm_num⟩, (constant_angle hs ht).le⟩
    · intro heq
      rw [← heq, dist_self] at hg
      linarith [hs.1]
    · intro heq
      rw [← heq, dist_self] at hh
      linarith [ht.1]

theorem tripod_not_cbb : ¬ LocallyCBB Tripod.{u} 0 := by
  intro hcbb
  let c : Tripod.{u} := armPoint 0 0
  obtain ⟨r, hr, hfour⟩ := hcbb c
  let t : unitInterval := ⟨min (r/2) 1, (lt_min (by linarith) (by norm_num)).le, min_le_right _ _⟩
  have ht : (0 : ℝ) < t := lt_min (by linarith) (by norm_num)
  have htr : (t : ℝ) < r := (min_le_left _ _).trans_lt (by linarith)
  have hrad (i : Fin 3) : dist c (armPoint i t) = t := by
    change dist (armPoint.{u} 0 0) (armPoint.{u} i t) = _
    rw [dist_armPoint]
    split <;> simp [ht.le]
  have hb (i : Fin 3) : armPoint i t ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_comm, hrad]
    exact htr
  have hc (i : Fin 3) : c ≠ armPoint i t := by
    intro heq
    have hd := hrad i
    rw [← heq, dist_self] at hd
    linarith
  have hang (i j : Fin 3) (hij : i ≠ j) :
      comparisonAngle 0 c (armPoint i t) (armPoint j t) = Real.pi := by
    apply angle_of_sum c _ _ ht ht (hrad i) (hrad j)
    simp [dist_armPoint, hij]
  have hav := hfour c (Metric.mem_ball_self hr) (armPoint 0 t) (hb 0)
    (armPoint 1 t) (hb 1) (armPoint 2 t) (hb 2)
    ⟨hc 0, hc 1, by norm_num⟩ ⟨hc 1, hc 2, by norm_num⟩ ⟨hc 2, hc 0, by norm_num⟩
  rw [hang 0 1 (by decide), hang 1 2 (by decide), hang 2 0 (by decide)] at hav
  linarith [Real.pi_pos]

end OMA.TripodCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511701.main) := by
  intro claim
  letI : CompactSpace ↥OMA.TripodCounterexample.tripodSet :=
    isCompact_iff_compactSpace.mp OMA.TripodCounterexample.tripod_compact
  exact OMA.TripodCounterexample.tripod_not_cbb
    (claim OMA.TripodCounterexample.Tripod 0 OMA.TripodCounterexample.tripod_length
      OMA.TripodCounterexample.tripod_hinge)
