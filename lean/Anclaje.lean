import Grafos
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Reducción de exponentes descomponibles al patrón de tres coordenadas

Damos un argumento de anclaje de Galvin y Larson usando las cotas
de Rango. No se exige que las tres coordenadas conserven el orden
lexicográfico. Basta que la primera sea no decreciente.
-/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe w
namespace Anclaje

variable {a b d α : O.{w}} {S : Set O.{w}} {f g : O.{w} → ℕ}
variable {e : ℕ → O.{w}}

def Rica (f g h : O.{w} → ℕ) (S : Set O.{w}) :=
  ∀ m, ∃ i > m, ∀ n, ∃ j > n, ∀ k, ∃ x ∈ S, f x = i ∧ g x = j ∧ k < h x

def Sube (f : O.{w} → ℕ) (S : Set O.{w}) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → f x ≤ f y

theorem colorear (f g h : O.{w} → ℕ)
    (asc : Sube f (Iio α))
    (buena : ∀ S ⊆ Iio α, Copia (· < ·) S α → Rica f g h S) : Falla α := by
  let p := fun x => f x + g x
  refine ⟨fun x y => p x < f y ∧ f y < h x ∧ h x < p y,?_,?_⟩
  · rintro _ _ _ _ _ _ ⟨_,_,u⟩ ⟨_,v,_⟩ ⟨t,_,_⟩
    exact (lt_irrefl _ (u.trans (t.trans v)))
  intro U inc copia
  have b := buena U inc copia
  obtain ⟨i,_,hi⟩ := b 0
  obtain ⟨j,_,hj⟩ := hi 0
  obtain ⟨k,hk,hk'⟩ := b (i+j)
  obtain ⟨x,hx,r,s,t⟩ := hj k
  obtain ⟨l,hl,hl'⟩ := hk' (h x)
  obtain ⟨y,hy,u,v,_⟩ := hl' 0
  refine ⟨x,hx,y,hy,?_,by simpa [p,r,s,u] using hk,by rwa [u],?_⟩
  · by_contra! w
    rcases w.eq_or_lt with w|w
    · subst y;omega
    have a := asc _ (inc hy) _ (inc hx) w
    omega
  · unfold p
    omega

def Tiene (e : ℕ → O.{w}) (d : O.{w}) : Prop := ∀ x < d, ∃ n, e n=x

def indice (e : ℕ → O.{w}) (x : O.{w}) : ℕ := by
  classical
  exact if h : ∃ n, e n = x then h.choose else 0

theorem igual (enum : Tiene e d) {x : O.{w}} (h : x < d) : e (indice e x)=x := by
  have hx := enum x h
  simpa only [indice,dite_eq_left hx] using hx.choose_spec

def tramo (e : ℕ → O.{w}) (d : O.{w}) (x : O.{w}) : ℕ := by
  classical
  exact if h : ∃ n, x ≤ e n ∧ e n < d then Nat.find h else 0

theorem numTramo (enum : Tiene e d) {x : O.{w}} (h : x < d) :
    x ≤ e (tramo e d x) ∧ e (tramo e d x) < d := by
  classical
  obtain ⟨n,w⟩ := enum x h
  have k : ∃ i, x ≤ e i ∧ e i < d := ⟨n,w.ge,w.symm ▸ h⟩
  simpa only [tramo,dite_eq_left k] using Nat.find_spec k

theorem tramo_le (enum : Tiene e d) {x y : O.{w}} (xy : x ≤ y) (h : y < d) :
    tramo e d x ≤ tramo e d y := by
  classical
  obtain ⟨v,u⟩ := numTramo enum h
  have t := xy.trans v
  have k : ∃ i, x ≤ e i ∧ e i < d := ⟨_,t,u⟩
  have l := Nat.find_min' k (show x ≤ e (tramo e d y) ∧ _ from ⟨t,u⟩)
  simpa only [tramo,dite_eq_left k] using l

theorem borrar (h : Alta (· < ·) a S) (no : ∀ j, ¬ Alta (· < ·) a (Fibra f S j))
    (n : ℕ) : Alta (· < ·) a {x | x ∈ S ∧ n < f x} := by
  rcases h.dos_colores {x | n < f x} with u|u
  · exact u
  obtain ⟨j,_,g⟩ := u.pocos_colores f (n+1) (fun _ hx =>
    Nat.lt_succ_of_le (le_of_not_gt hx.2))
  exact (no _ (g.subir fun _ hx => ⟨hx.1.1,hx.2⟩)).elim

theorem grande (h : Alta (· < ·) a S) (no : ∀ j, ¬ Alta (· < ·) a (Fibra f S j))
    (sub : Sube f S) (l : b+1 ≤ a) (n : ℕ) :
    ∃ j > n, Alta (· < ·) b (Fibra f S j) := by
  obtain ⟨j,g⟩ := ((borrar h no n).bajar l).suma_numerable f
    (fun _ hx _ hy => sub _ hx.1 _ hy.1)
  obtain ⟨x,hx,q⟩ := g.hay
  exact ⟨j,q ▸ hx.2,g.subir (fun _ t => ⟨t.1.1,t.2⟩)⟩

theorem ilimitado (h : Alta (· < ·) (1:O.{w}) S) (enum : Tiene e d) (inc : S ⊆ Iio d)
    (n : ℕ) : ∃ x ∈ S, n < indice e x := by
  by_contra! k
  obtain ⟨j,_,u⟩ := h.pocos_colores (indice e) (n+1)
    (fun _ hx => Nat.lt_succ_of_le (k _ hx))
  have g : ω^(1:O.{w}) ≤ 1 := by
    apply u.cota (fun _ => 0) _ (fun _ _ => zero_lt_one)
    intro x hx y hy t
    have q := (igual enum (inc hx.1)).symm.trans
      ((congrArg e (hx.2.trans hy.2.symm)).trans (igual enum (inc hy.1)))
    exact (t.ne q).elim
  rw [opow_one] at g
  exact one_lt_omega0.not_ge g

theorem aumentar (p : 0 < a) {x : O.{w}} (u : x < ω^a) : x+1 < ω^a := by
  have w : (1:O.{w}) < ω^a := by
    simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr p
  exact isPrincipal_add_omega0_opow _ u w

theorem no_cabe (v : O.{w} → O.{w}) (u : Creciente (· < ·) S v)
    (p : 0<a) (k : d < ω^a) (l : ∀ x ∈ S, v x ≤ d) :
    ¬ Alta (· < ·) a S := by
  intro t
  exact (aumentar p k).not_ge (t.cota v (d+1)
    (fun x hx => lt_of_le_of_lt (l x hx) (lt_add_of_pos_right d zero_lt_one)) u)

theorem resto {x y : O.{w}} (xy : x < y) (q : x/d = y/d) : x%d < y%d := by
  apply (add_lt_add_iff_left (d*(x/d))).mp
  rw [div_add_mod x d,q,div_add_mod y d]
  exact xy

theorem fibras (l : 0 < b) (u : ∀ x ∈ S, x/(ω^a) ≤ d) (p : d < ω^b) :
    ¬ Alta (· < ·) (a+b) S := by
  intro h
  have v := h.cota id (ω^a * (d+1)) (fun x hx => by
    rw [← Order.succ_eq_add_one]
    exact (Ordinal.div_le (opow_pos a omega0_pos).ne').mp (u x hx))
    (fun _ _ _ _ z => z)
  rw [opow_add] at v
  exact (mul_lt_mul_of_pos_left (aumentar l p) (opow_pos a omega0_pos)).not_ge v

def natural (x : O.{w}) : ℕ := by
  classical
  exact if h : x < ω then (lt_omega0.mp h).choose else 0

theorem natural_eq {x : O.{w}} (h : x < ω) : x = (natural x : O.{w}) := by
  unfold natural
  split
  · exact (lt_omega0.mp h).choose_spec
  · contradiction

theorem cociente (a : O.{w}) {x : O.{w}} (h : x < ω^(a+b)) : x/(ω^a) < ω^b := by
  rw [opow_add] at h
  exact (lt_mul_iff_div_lt (opow_pos a omega0_pos).ne').mp h

theorem propio (a b : O.{w}) {x : O.{w}} (h : x < ω^a) : x < ω^(a+b) :=
  h.trans_le ((opow_le_opow_iff_right one_lt_omega0).mpr le_self_add)

theorem cabe (enum : Tiene e (ω^(a+b))) : Tiene e (ω^a) :=
  fun x hx => enum x (propio a b hx)

theorem superior (enum : Tiene e (ω^(a+b))) : Tiene e (ω^b) :=
  fun x hx => enum x (hx.trans_le ((opow_le_opow_iff_right one_lt_omega0).mpr le_add_self))

/-- Si el último sumando es uno, los índices de los bloques son naturales. -/
theorem sucesor (p : 2 ≤ a) (enum : Tiene e (ω^(a+1))) :
    Falla (ω^(a+1)) := by
  have pa : 0 < a := lt_of_lt_of_le (zero_lt_two : (0:O.{w})<2) p
  have ac (x) (hx : x ∈ Iio (ω^(a+1))) : x/(ω^a)<ω := by
    simpa using (cociente a (b:=1) hx)
  let f := fun x => natural (x/(ω^a))
  let g := fun x => tramo e (ω^a) (x%(ω^a))
  have asc : Sube f (Iio (ω^(a+1))) := by
    intro x hx y hy t
    apply Nat.cast_le (α:=O.{w}) |>.mp
    have h := Ordinal.div_le_left t.le (ω^a)
    rw [natural_eq (ac x hx),natural_eq (ac y hy)] at h
    exact h
  apply colorear f g (indice e) asc
  intro S inc copia
  have no : ∀ i, ¬ Alta (· < ·) (a+1) (Fibra f S i) := by
    intro i
    apply fibras (d:=(i:O.{w})) zero_lt_one _ (by rw [opow_one];exact natCast_lt_omega0 _)
    intro x hx
    exact ((natural_eq (ac x (inc hx.1))).trans (congrArg (fun l : ℕ => (l:O.{w})) hx.2)).le
  intro m
  obtain ⟨i,hi,t⟩ := grande copia.alta no (fun x hx y hy => asc _ (inc hx) _ (inc hy))
    (b:=a) le_rfl m
  refine ⟨i,hi,?_⟩
  let S₁ := Fibra f S i
  have igualF (x y) (hx : x ∈ S₁) (hy : y ∈ S₁) : x/(ω^a) = y/(ω^a) :=
    (natural_eq (ac x (inc hx.1))).trans
      ((congrArg (fun l : ℕ => (l:O.{w})) (hx.2.trans hy.2.symm)).trans
        (natural_eq (ac y (inc hy.1))).symm)
  have creciente : Creciente (· < ·) S₁ (fun x => x%(ω^a)) :=
    fun _ hx _ hy lt => resto lt (igualF _ _ hx hy)
  have sub : Sube g S₁ := fun _ hx _ hy z =>
    tramo_le (cabe enum) (creciente _ hx _ hy z).le (mod_lt _ (opow_pos _ omega0_pos).ne')
  have corte (x) (_hx : x ∈ S₁) : x%(ω^a) ≤ e (g x) ∧ e (g x) < ω^a :=
    numTramo (cabe enum) (mod_lt _ (opow_pos _ omega0_pos).ne')
  have no₁ : ∀ j, ¬ Alta (· < ·) a (Fibra g S₁ j) := by
    intro j u
    obtain ⟨x,hx,k⟩ := u.hay
    refine no_cabe (fun y => y%(ω^a))
      (fun _ hy _ hz => creciente _ hy.1 _ hz.1) pa (corte x hx).2 ?_ u
    intro y hy
    rw [k,← hy.2]
    exact (corte y hy.1).1
  intro n
  obtain ⟨j,hj,w⟩ := grande t no₁ sub (b:=1) (by rwa [one_add_one_eq_two]) n
  refine ⟨j,hj,?_⟩
  intro k
  obtain ⟨x,hx,b⟩ := ilimitado w enum (fun _ hy => inc hy.1.1) k
  exact ⟨x,hx.1.1,hx.1.2,hx.2,b⟩

/-- Para un intervalo acotado de índices, una fibra debe ser infinita. -/
theorem mucho (h : Alta (· < ·) a S) (l : 0<b) (k : 1+b≤a)
    (u : ∀ x ∈ S, x/(ω^a) ≤ d) (p : d < ω^b) :
    ∃ j, Alta (· < ·) (1:O.{w}) (Fibra (fun x => x/(ω^a)) S j) := by
  by_contra! todos
  have z := (h.bajar k).producto (fun x => x/(ω^a)) (s:=(· < ·))
    (fun x y => (lt_asymm x y))
    (fun _ _ _ _ h => (Ordinal.div_le_left h.le _).eq_or_lt) todos
  refine no_cabe id (fun _ _ _ _ t => t) l p ?_ z
  rintro _ ⟨x,hx,rfl⟩
  exact u x hx

theorem intervaloGrande (hb : 2≤b) (ab : 1+b≤a)
    (enum : Tiene e (ω^(a+b))) : Falla (ω^(a+b)) := by
  have pb : 0<b := lt_of_lt_of_le (zero_lt_two : (0:O.{w})<2) hb
  let o := fun x => x/(ω^a)
  let f := fun x => tramo e (ω^b) (o x)
  let g := fun x => indice e (o x)
  have asc : Sube f (Iio (ω^(a+b))) := fun _ _ _ hy lt =>
    tramo_le (superior enum) (Ordinal.div_le_left lt.le _) (cociente a hy)
  apply colorear f g (indice e) asc
  intro S inc copia
  have fr (x) (hx : x ∈ S) : o x ≤ e (f x) ∧ e (f x) < ω^b :=
    numTramo (superior enum) (cociente a (inc hx))
  have gr (x) (hx : x ∈ S) : e (g x)=o x :=
    igual (superior enum) (cociente a (inc hx))
  have no : ∀ i, ¬ Alta (· < ·) (a+b) (Fibra f S i) := by
    intro i u
    obtain ⟨x,hx,rfl⟩ := u.hay
    refine fibras pb ?_ (fr x hx).2 u
    intro y hy
    rw [← hy.2]
    exact (fr y hy.1).1
  intro m
  have cota : a+1+1≤a+b := by
    rw [add_assoc,one_add_one_eq_two];exact add_le_add_right hb _
  obtain ⟨i,hi,t⟩ := grande copia.alta no (fun _ hx _ hy => asc _ (inc hx) _ (inc hy))
    cota m
  refine ⟨i,hi,?_⟩
  let S₁ := Fibra f S i
  have no₁ : ∀ j, ¬ Alta (· < ·) (a+1) (Fibra g S₁ j) := by
    intro j u
    have eq (x) (hx : x ∈ Fibra g S₁ j) : o x=e j :=
      (gr x hx.1.1).symm.trans (congrArg e hx.2)
    have l := u.cota (fun x => x%(ω^a)) (ω^a)
      (fun _ _ => mod_lt _ (opow_pos _ omega0_pos).ne')
      (fun _ hx _ hy lt => resto lt ((eq _ hx).trans (eq _ hy).symm))
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right a zero_lt_one)).not_ge l
  intro n
  have v := borrar t no₁ n
  obtain ⟨x,hx,hxi⟩ := t.hay
  have l : e i < ω^b := hxi ▸ (fr x hx).2
  obtain ⟨j,w⟩ := mucho (v.bajar le_self_add) pb ab (fun y hy => by
    rw [← hy.1.2];exact (fr y hy.1.1).1) l
  obtain ⟨x,u,q⟩ := w.hay
  refine ⟨g x,u.2,?_⟩
  intro k
  obtain ⟨y,hy,l⟩ := ilimitado w enum (fun _ hz => inc hz.1.1.1) k
  exact ⟨y,hy.1.1.1,hy.1.1.2,congrArg (indice e) (hy.2.trans q.symm),l⟩

theorem quitar (d : O.{w}) (p : d≠0) :
    (∃ ξ : O.{w}, d = ω^ξ) ∨ (∃ a ξ : O.{w}, d = a+ω^ξ ∧ ω^ξ ≤ a) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    let z := log ω d
    let r := d-ω^z
    have suma : ω^z+r=d := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω p)
    have l : r < d := sub_omega0_opow_log_lt p
    by_cases n : r=0
    · exact .inl ⟨z,by simpa [n] using suma.symm⟩
    right
    rcases ih _ l n with ⟨ξ,h⟩|⟨a,ξ,h,k⟩
    · refine ⟨ω^z,ξ,by rw [← h,suma],?_⟩
      have m := log_mono_right ω l.le
      rw [h,log_opow one_lt_omega0] at m
      exact (opow_le_opow_iff_right one_lt_omega0).mpr m
    · exact ⟨ω^z+a,ξ,by rw [add_assoc,← h,suma],k.trans le_add_self⟩

theorem negativo {d : O.{w}} (num : d.card ≤ ℵ₀)
    (p : d≠0) (dos : d≠2) (np : ∀ ξ : O.{w}, d≠ω^ξ) : Falla (ω^d) := by
  rcases quitar d p with ⟨ξ,h⟩|⟨a,ξ,h,k⟩
  · exact (np ξ h).elim
  have enum : (ω^d).card ≤ ℵ₀ :=
    (card_opow_le _ _).trans (max_le le_rfl (max_le card_omega0.le num))
  obtain ⟨e,he⟩ := de_cardinal enum
  subst d
  by_cases n : ξ=0
  · subst ξ
    rw [opow_zero] at k he dos ⊢
    have l : 1 < a := lt_of_le_of_ne k (fun t => dos (by rw [← t, one_add_one_eq_two]))
    have u := Order.succ_le_of_lt l
    rw [Order.succ_eq_add_one,one_add_one_eq_two] at u
    exact sucesor u he
  have w : 1 < ω^ξ := by
    have q : 0<ξ := lt_of_le_of_ne zero_le (Ne.symm n)
    simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr q
  have u := Order.succ_le_of_lt w
  rw [Order.succ_eq_add_one,one_add_one_eq_two] at u
  exact intervaloGrande u (by rwa [add_omega0_opow w]) he

end Anclaje
end Particion592.Rangos

#check Particion592.Rangos.Anclaje.negativo
#print axioms Particion592.Rangos.Anclaje.negativo
