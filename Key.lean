import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The local-to-global part of the standard-SDP bound.
   The scalar certificate and construction of the pair law are external. -/
noncomputable section
open Finset
namespace Pivot

structure Edge where
  neg : Bool
  x : ℝ
  p : ℝ
  t : ℝ
  w : ℝ

def price (c : Edge) : ℝ := if c.neg then 1-c.x else c.x
def budget (c : Edge) : ℝ := (399/200 : ℝ) * price c
def g (a b c : Edge) : ℝ := 1-c.x-(1-a.x)*(1-b.x)
def tax (a b c : Edge) : ℝ := a.w*b.w*g a b c
def joint (a b c : Edge) (r : ℝ) : ℝ := a.p*b.p + r*a.t*b.t*g a b c
def gain (c : Edge) (p q j : ℝ) : ℝ :=
  budget c * (p+q-j) - if c.neg then j else p+q-2*j
def net (a b c : Edge) (r : ℝ) : ℝ :=
  gain c a.p b.p (joint a b c r) - tax a b c
def ok (r : ℝ) := 63/100 ≤ r ∧ r ≤ 1

theorem polynomial (a b c : Edge) (r : ℝ) :
    net a b c r =
      (budget c - (if c.neg then 0 else 1))*(a.p+b.p) +
      ((if c.neg then -1 else 2) - budget c)*joint a b c r - tax a b c := by
  unfold net gain
  cases h : c.neg <;> simp <;> ring

variable {V : Type} [DecidableEq V]
abbrev Graph (V : Type) := V → V → Edge
def loss (e : Graph V) (f : V → ℕ) (j k : V) : ℝ :=
  if f j = f k then (if (e j k).neg then 1 else 0)
  else (if (e j k).neg then 0 else 1)
def bit (A : Finset V) (j : V) : ℝ := if j ∈ A then 1 else 0
def step (e : Graph V) (A : Finset V) (j k : V) : ℝ :=
  gain (e j k) (bit A j) (bit A k) (bit A j * bit A k)

def margin (e : Graph V) (f : V → ℕ) (U : Finset V) : ℝ :=
  ∑ j ∈ U, ∑ k ∈ U, (budget (e j k) - loss e f j k)
def extend (A : Finset V) (f : V → ℕ) (j : V) : ℕ :=
  if j ∈ A then 0 else f j + 1

theorem splitStep (e : Graph V) (A : Finset V) (f : V → ℕ) (j k : V) :
    budget (e j k) - loss e (extend A f) j k =
    step e A j k + (if j ∉ A then
      (if k ∉ A then budget (e j k) - loss e f j k else 0) else 0) := by
  by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;>
    cases hs : (e j k).neg <;>
    simp [step, gain, bit, loss, extend, hj, hk, hs]; ring

theorem peel (e : Graph V) (A U : Finset V) (f : V → ℕ) :
    margin e (extend A f) U =
    (∑ j ∈ U, ∑ k ∈ U, step e A j k) + margin e f (U \ A) := by
  unfold margin
  simp_rw [splitStep, sum_add_distrib]
  congr 1
  have h : U \ A = U.filter (fun j => j ∉ A) := by ext; simp
  rw [h, sum_filter]
  apply sum_congr rfl
  intro i _
  rw [sum_filter]
  by_cases hi : i ∈ A <;> simp [hi]

-- Projection onto the orthogonal complement of the pivot.
omit [DecidableEq V] in
theorem residual {D : Type} (S : Finset D) (v : V → D → ℝ) (e : Graph V)
    (gram : ∀ i j, ∑ d ∈ S, v i d * v j d = 1-(e i j).x)
    (diag : ∀ i, (e i i).x = 0)
    (i j k : V) :
    g (e i j) (e i k) (e j k) =
    ∑ d ∈ S, (v j d - (1-(e i j).x)*v i d)*(v k d - (1-(e i k).x)*v i d) := by
  have expand (a b c d : ℝ) : (a-b)*(c-d) = a*c-d*a-(b*c-b*d) := by ring
  simp_rw [expand]
  simp only [sum_sub_distrib]
  have aux (x : ℝ) (u w : V) :
      (∑ d ∈ S, x * v u d * v w d) = x*(1-(e u w).x) := by
    rw [← gram, mul_sum]; apply sum_congr rfl; intros; ring
  have aux2 (x y : ℝ) :
      (∑ d ∈ S, x*v i d * (y*v i d)) = x*y := by
    have hh : (∑ d ∈ S, v i d*v i d) = 1 := by simp [gram, diag]
    calc
      _ = x*y*(∑ d ∈ S, v i d*v i d) := by
        rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ = _ := by rw [hh, mul_one]
  rw [gram, aux, aux, aux2]
  unfold g
  ring

def total (U : Finset V) (F : V → V → V → ℝ) :=
  ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, F i j k
def charge (e : Graph V) (i j k : V) := tax (e i j) (e i k) (e j k)

omit [DecidableEq V] in
theorem psd {D : Type} (S : Finset D) (v : V → D → ℝ) (e : Graph V)
    (gram : ∀ i j, ∑ d ∈ S, v i d * v j d = 1-(e i j).x)
    (diag : ∀ i, (e i i).x = 0) (U : Finset V) :
    0 ≤ total U (charge e) := by
  apply sum_nonneg
  intro i _
  let z := fun j d => (e i j).w * (v j d - (1-(e i j).x)*v i d)
  have ident (j k : V) : charge e i j k = ∑ d ∈ S, z j d*z k d := by
    unfold charge tax z
    rw [residual S v e gram diag, mul_sum]
    apply sum_congr rfl; intros; ring
  simp_rw [ident]
  have sw (j : V) : (∑ k ∈ U, ∑ d ∈ S, z j d*z k d) =
      ∑ d ∈ S, ∑ k ∈ U, z j d*z k d := sum_comm
  simp_rw [sw]
  rw [sum_comm]
  apply sum_nonneg
  intro d _
  rw [← sum_mul_sum]
  exact mul_self_nonneg _

omit [DecidableEq V] in
theorem cycleSum (U : Finset V) (F : V → V → V → ℝ) :
    total U (fun i j k => F j k i) = total U F := by
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intros
  exact sum_comm

omit [DecidableEq V] in
theorem cyclic (U : Finset V) (F : V → V → V → ℝ)
    (h : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, 0 ≤ F i j k + F j k i + F k i j) :
    0 ≤ total U F := by
  have hp : 0 ≤ total U (fun i j k => F i j k + F j k i + F k i j) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => sum_nonneg fun k hk => h i hi j hj k hk
  have he : total U (fun i j k => F i j k + F j k i + F k i j) =
      total U F + total U (fun i j k => F j k i) + total U (fun i j k => F k i j) := by
    simp only [total, sum_add_distrib]
  rw [he, cycleSum U (fun i j k => F j k i), cycleSum U F] at hp
  linarith

-- No independence assumption: only the first two moments matter.
structure Law (e : Graph V) (U : Finset V) where
  prob : V → Finset V → ℝ
  nn : ∀ i ∈ U, ∀ A ∈ U.powerset, 0 ≤ prob i A
  live : ∀ i ∈ U, ∃ A ∈ U.powerset, 0 < prob i A
  support : ∀ i ∈ U, ∀ A ∈ U.powerset, 0 < prob i A → A.Nonempty
  first : ∀ i ∈ U, ∀ j ∈ U, ∑ A ∈ U.powerset, prob i A * bit A j = (e i j).p
  second : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, j ≠ k → ∃ r, ok r ∧
    ∑ A ∈ U.powerset, prob i A * (bit A j * bit A k) =
      joint (e i j) (e i k) (e j k) r

def mean {e : Graph V} {U : Finset V} (L : Law e U) (i j k : V) :=
  ∑ A ∈ U.powerset, L.prob i A * step e A j k

theorem expectation {e : Graph V} {U : Finset V} (L : Law e U)
    {i j k : V} (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U) :
    mean L i j k = gain (e j k) (e i j).p (e i k).p
      (∑ A ∈ U.powerset, L.prob i A * (bit A j * bit A k)) := by
  rw [← L.first i hi j hj, ← L.first i hi k hk]
  unfold mean step gain
  cases hs : (e j k).neg <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib] <;> apply sum_congr rfl <;> intros <;> ring

def bounds (a : Edge) :=
  0 ≤ a.t ∧ a.t ≤ (11/10)*a.p ∧ a.t ≤ (11/10)*(1-a.p)

theorem diagonal (a c : Edge) (hx : c.x = 0) (hs : c.neg = false) (hb : bounds a) :
    gain c a.p a.p (joint a a c (63/100)) ≤ gain c a.p a.p a.p := by
  obtain ⟨ht, hp, hq⟩ := hb
  have h := mul_le_mul hp hq ht (ht.trans hp)
  have h' : 0 ≤ a.t*a.t := mul_self_nonneg _
  have h'' : 0 ≤ a.t*a.t*((1-a.x)*(1-a.x)) := mul_nonneg h' (mul_self_nonneg _)
  simp only [gain, joint, g, budget, price, hx, hs, Bool.false_eq_true, ite_false]
  linarith

def triangles (e : Graph V) :=
  ∀ i j k r s t, ok r → ok s → ok t →
    0 ≤ net (e i j) (e i k) (e j k) r +
        net (e j k) (e j i) (e k i) s +
        net (e k i) (e k j) (e i j) t

theorem lower {e : Graph V} {U : Finset V} (L : Law e U)
    (dx : ∀ i, (e i i).x = 0) (ds : ∀ i, (e i i).neg = false)
    (hb : ∀ i j, bounds (e i j))
    {i j k : V} (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U) :
    ∃ r, ok r ∧ net (e i j) (e i k) (e j k) r ≤ mean L i j k - charge e i j k := by
  rw [expectation L hi hj hk]
  unfold net charge
  by_cases hjk : j = k
  · subst k
    have hbit (A : Finset V) : bit A j * bit A j = bit A j := by
      unfold bit; split <;> simp
    simp_rw [hbit, L.first i hi j hj]
    exact ⟨63/100, ⟨le_rfl, by linarith⟩,
      sub_le_sub (diagonal _ _ (dx j) (ds j) (hb i j)) le_rfl⟩
  · obtain ⟨r, hr, h⟩ := L.second i hi j hj k hk hjk
    exact ⟨r,hr,by rw [h]⟩

theorem existsStep {e : Graph V} {U : Finset V} (L : Law e U)
    (hu : U.Nonempty) (h : 0 ≤ total U (mean L)) :
    ∃ A ⊆ U, A.Nonempty ∧ 0 ≤ ∑ j ∈ U, ∑ k ∈ U, step e A j k := by
  by_contra hn
  apply (not_lt_of_ge h)
  apply sum_neg _ hu
  intro i hi
  have rearr : (∑ j ∈ U, ∑ k ∈ U, mean L i j k) =
      ∑ A ∈ U.powerset, L.prob i A * (∑ j ∈ U, ∑ k ∈ U, step e A j k) := by
    simp only [mean, mul_sum]
    conv => rhs; rw [sum_comm]
    apply sum_congr rfl
    intros; exact sum_comm
  rw [rearr]
  have strict (A : Finset V) (ha : A ∈ U.powerset) (hp : 0 < L.prob i A) :
      L.prob i A * (∑ j ∈ U, ∑ k ∈ U, step e A j k) < 0 := by
    apply mul_neg_of_pos_of_neg hp
    exact lt_of_not_ge fun hz => hn ⟨A, mem_powerset.mp ha, L.support i hi A ha hp, hz⟩
  apply sum_neg'
  · intro A ha
    rcases (L.nn i hi A ha).eq_or_lt with he|hp
    · rw [← he, zero_mul]
    · exact (strict A ha hp).le
  · obtain ⟨A,ha,hp⟩ := L.live i hi
    exact ⟨A,ha,strict A ha hp⟩

theorem assemble {D : Type} (S : Finset D) (v : V → D → ℝ) (e : Graph V)
    (gram : ∀ i j, ∑ d ∈ S, v i d * v j d = 1-(e i j).x)
    (dx : ∀ i, (e i i).x = 0) (ds : ∀ i, (e i i).neg = false)
    (hb : ∀ i j, bounds (e i j))
    (cert : triangles e) (laws : ∀ U : Finset V, Law e U) (U : Finset V) :
    ∃ f : V → ℕ, 0 ≤ margin e f U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with he|hu
    · exact ⟨fun _ => 0, by simp [margin, he]⟩
    let L := laws U
    have h : 0 ≤ total U (fun i j k => mean L i j k - charge e i j k) := by
      apply cyclic
      intro i hi j hj k hk
      obtain ⟨r,hr,ar⟩ := lower L dx ds hb hi hj hk
      obtain ⟨s,hs,as'⟩ := lower L dx ds hb hj hk hi
      obtain ⟨t,ht,at'⟩ := lower L dx ds hb hk hi hj
      exact (cert i j k r s t hr hs ht).trans (add_le_add (add_le_add ar as') at')
    have hsum : 0 ≤ total U (mean L) := by
      have ht := psd S v e gram dx U
      simp only [total, sum_sub_distrib] at h
      exact ht.trans (sub_nonneg.mp h)
    obtain ⟨A,ha,hne,hstep⟩ := existsStep L hu hsum
    obtain ⟨f,hf⟩ := ih (U \ A) (sdiff_ssubset ha hne)
    exact ⟨extend A f, by rw [peel]; exact add_nonneg hstep hf⟩

theorem bound399 {D : Type} (S : Finset D) (v : V → D → ℝ) (e : Graph V)
    (gram : ∀ i j, ∑ d ∈ S, v i d * v j d = 1-(e i j).x)
    (dx : ∀ i, (e i i).x = 0) (ds : ∀ i, (e i i).neg = false)
    (hb : ∀ i j, bounds (e i j))
    (cert : triangles e) (laws : ∀ U : Finset V, Law e U) (U : Finset V) :
    ∃ f : V → ℕ, (∑ j ∈ U, ∑ k ∈ U, loss e f j k) ≤
      (399/200 : ℝ) * ∑ j ∈ U, ∑ k ∈ U, price (e j k) := by
  obtain ⟨f,hf⟩ := assemble S v e gram dx ds hb cert laws U
  refine ⟨f, ?_⟩
  simp only [margin, sum_sub_distrib, budget] at hf
  simp only [mul_sum]
  exact sub_nonneg.mp hf

#print axioms polynomial
#print axioms splitStep
#print axioms peel
#print axioms residual
#print axioms psd
#print axioms cycleSum
#print axioms cyclic
#print axioms expectation
#print axioms diagonal
#print axioms lower
#print axioms existsStep
#print axioms assemble
#print axioms bound399
end Pivot

namespace Pivot
noncomputable section
open Finset

def endpoint (r : ℝ) : Prop := r = 63/100 ∨ r = 1

theorem endpoints (a b c : Edge) (K r : ℝ) (hr : ok r)
    (h : ∀ q, endpoint q → 0 ≤ net a b c q + K) :
    0 ≤ net a b c r + K := by
  obtain ⟨hl,hu⟩ := hr
  have l := mul_nonneg (sub_nonneg.mpr hu) (h _ (Or.inl rfl))
  have u := mul_nonneg (sub_nonneg.mpr hl) (h _ (Or.inr rfl))
  rw [polynomial] at l u ⊢
  unfold joint at l u ⊢
  linarith only [l,u]

def scalar (E : Bool → ℝ → Edge) : Prop :=
  ∀ (a b c : Bool) (x y z r s t : ℝ),
    0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
    x ≤ y + z → y ≤ z + x → z ≤ x + y →
    endpoint r → endpoint s → endpoint t →
    0 ≤ net (E a x) (E b y) (E c z) r +
        net (E c z) (E a x) (E b y) s +
        net (E b y) (E c z) (E a x) t

theorem interpolate (E : Bool → ℝ → Edge) (H : scalar E)
    (a b c : Bool) (x y z r s t : ℝ)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (hx : x ≤ y + z) (hy : y ≤ z + x) (hz : z ≤ x + y)
    (hr : ok r) (hs : ok s) (ht : ok t) :
    0 ≤ net (E a x) (E b y) (E c z) r +
        net (E c z) (E a x) (E b y) s +
        net (E b y) (E c z) (E a x) t := by
  rw [add_assoc]
  apply endpoints _ _ _ _ _ hr
  intro u hu
  rw [add_left_comm]
  apply endpoints _ _ _ _ _ hs
  intro v hv
  rw [← add_assoc, add_comm]
  apply endpoints _ _ _ _ _ ht
  intro w hw
  rw [add_comm, add_comm (net _ _ _ v)]
  exact H a b c x y z u v w x0 x1 y0 y1 z0 z1 hx hy hz hu hv hw

-- Original complete graph, ordered-pair convention. This reduction separates
-- the two external inputs: the scalar box check and the moment construction.
theorem standardReduction {n : ℕ} (neg : Fin n → Fin n → Bool)
    (x : Fin n → Fin n → ℝ) (v : Fin n → Fin n → ℝ)
    (symN : ∀ i j, neg i j = neg j i) (loops : ∀ i, neg i i = false)
    (symX : ∀ i j, x i j = x j i) (dx : ∀ i, x i i = 0)
    (lo : ∀ i j, 0 ≤ x i j) (hi : ∀ i j, x i j ≤ 1)
    (tri : ∀ i j k, x i j ≤ x i k + x j k)
    (gram : ∀ i j, ∑ d, v i d * v j d = 1 - x i j)
    (p t w : Bool → ℝ → ℝ)
    (hb : ∀ a y, 0 ≤ y → y ≤ 1 → bounds ⟨a,y,p a y,t a y,w a y⟩)
    (hc : scalar (fun a y => ⟨a,y,p a y,t a y,w a y⟩))
    (hl : ∀ U : Finset (Fin n), Law (fun i j =>
      ⟨neg i j,x i j,p (neg i j) (x i j),t (neg i j) (x i j),w (neg i j) (x i j)⟩) U) :
    ∃ f : Fin n → ℕ, (∑ i, ∑ j, (if f i = f j then (if neg i j then 1 else 0)
      else (if neg i j then 0 else 1) : ℝ)) ≤
        (399/200 : ℝ) * ∑ i, ∑ j, (if neg i j then 1-x i j else x i j) := by
  let E := fun a y => Edge.mk a y (p a y) (t a y) (w a y)
  let e := fun i j => E (neg i j) (x i j)
  have sym (i j) : e i j = e j i := by
    unfold e; rw [symN i j, symX i j]
  have cert : triangles e := by
    intro i j k r s q hr hs hq
    rw [sym j i, sym k i, sym k j]
    apply interpolate E hc _ _ _ _ _ _ _ _ _ (lo i j) (hi i j) (lo i k) (hi i k)
      (lo j k) (hi j k) (tri i j k) _ _ hr hs hq
    · rw [add_comm, symX j k]; exact tri i k j
    · rw [symX i j, symX i k]; exact tri j k i
  exact bound399 univ v e gram dx loops (fun i j =>
    hb _ _ (lo i j) (hi i j)) cert hl univ

#print axioms endpoints
#print axioms interpolate
#print axioms standardReduction
end
end Pivot
