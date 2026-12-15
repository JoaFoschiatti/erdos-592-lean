import Normalizacion
import Ordinales
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Codificación de los órdenes de la parte positiva

Para transferir una coloración al modelo de listas basta una aplicación
estrictamente creciente en el ordinal y una cota por una potencia menor
para cada cabecera. La dirección inversa de la estimación se obtiene para
el conjunto seleccionado con el lema de las tareas pendientes.
-/

noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace Particion592.Modelos
universe w u v
abbrev O := Ordinal.{w}

structure Medida (B : Type u) (r : B → B → Prop) (a : O.{w}) where
  ind : B → O.{w}
  acotada : ∀ x, ind x < ω^a
  orden : ∀ x y, r x y → ind x < ind y

structure Escala (V : Type u) (r : V → V → Prop) (d : O.{w}) where
  nombre : V → ℕ
  cota : ℕ → O.{w}
  codigo : V → O.{w}
  menor : ∀ i, cota i < ω^d
  cabe : ∀ x, codigo x < ω^(cota (nombre x))
  orden : ∀ x y, r x y →
    nombre x < nombre y ∨ (nombre x = nombre y ∧ codigo x < codigo y)

def inicio (u : ℕ → O.{w}) : ℕ → O.{w}
  | 0 => 0
  | i+1 => inicio u i + ω^(u i)

theorem inicio_mono (u : ℕ → O.{w}) : Monotone (inicio u) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [inicio]
  exact le_self_add

theorem inicio_cota {a : O.{w}} {u : ℕ → O.{w}} (h : ∀ i, u i < a) (n : ℕ) :
    inicio u n < ω^a := by
  induction n with
  | zero => exact opow_pos _ omega0_pos
  | succ n ih =>
    rw [inicio]
    exact isPrincipal_add_omega0_opow _ ih ((opow_lt_opow_iff_right one_lt_omega0).mpr (h n))

theorem en_orden {a b : O.{w}} {u : ℕ → O.{w}} {i j : ℕ}
    (hi : a < ω^(u i)) (h : i < j ∨ (i=j ∧ a<b)) :
    inicio u i + a < inicio u j + b := by
  rcases h with lt|⟨rfl,ab⟩
  · have g : inicio u i + a < inicio u (i+1) := by
      rw [inicio]
      exact (add_lt_add_iff_left _).mpr hi
    exact g.trans_le ((inicio_mono u lt).trans le_self_add)
  exact (add_lt_add_iff_left _).mpr ab

variable {V : Type u} {r : V → V → Prop} {a d : O.{w}}

def Escala.medida (h : Escala V r d) : Medida V r (ω^d) where
  ind x := inicio h.cota (h.nombre x) + h.codigo x
  acotada x := isPrincipal_add_omega0_opow _ (inicio_cota h.menor _)
    ((h.cabe x).trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (h.menor _)))
  orden x y hr := en_orden (h.cabe x) (h.orden x y hr)

theorem potencia_numerable (h : a.card ≤ ℵ₀) : (ω^a).card ≤ ℵ₀ := by
  exact (card_opow_le _ _).trans (max_le le_rfl (max_le card_omega0.le h))

/-- Normalización sobre cualquier modelo con cabeceras y cotas por bloque. -/
theorem Escala.normalizada (M : Escala V r d) (num : d.card ≤ ℵ₀)
    {Y : Type v} {s G : Y → Y → Prop}
    (sim : ∀ {x y}, G x y → G y x)
    (tri : ∀ x y z, G x y → G x z → G y z → False)
    (S : Set Y) (c : Rangos.Copia s S (ω^(ω^d))) :
    ∃ f : V → Y, (∀ x, f x ∈ S) ∧
      ∀ x y, r x y → s (f x) (f y) ∧ (M.nombre x = M.nombre y → ¬G (f x) (f y)) := by
  obtain ⟨e,he,red,ant⟩ := Rangos.normalizar
    (potencia_numerable (potencia_numerable num)) M.menor sim tri S c
  let t := fun x => Ordinal.ToType.mk (o:=ω^(M.cota (M.nombre x))) ⟨M.codigo x,M.cabe x⟩
  refine ⟨fun x => e _ (t x),fun _ => he _ _,?_⟩
  intro x y h
  rcases M.orden x y h with l|⟨eq,g⟩
  · exact ⟨ant _ _ l _ _,fun f => (l.ne f).elim⟩
  have aux (i j : ℕ) (hi : M.codigo x < ω^(M.cota i)) (hj : M.codigo y < ω^(M.cota j))
      (ig : i=j) :
      s (e i (Ordinal.ToType.mk ⟨M.codigo x,hi⟩)) (e j (Ordinal.ToType.mk ⟨M.codigo y,hj⟩)) ∧
       ¬G (e i (Ordinal.ToType.mk ⟨M.codigo x,hi⟩)) (e j (Ordinal.ToType.mk ⟨M.codigo y,hj⟩)) := by
    subst j
    exact red i _ _ (Ordinal.ToType.mk.lt_iff_lt.mpr g)
  have q := aux _ _ (M.cabe x) (M.cabe y) eq
  exact ⟨q.1,fun _ => q.2⟩

def natural : Medida ℕ (· < ·) (ω^(0:O.{w})) where
  ind n := n
  acotada n := by rw [opow_zero,opow_one];exact natCast_lt_omega0 _
  orden _ _ lt := Nat.cast_lt.mpr lt

section Finitas
variable {B : Type u} {s : B → B → Prop}
variable (M : Medida B s a)

def pareja (m b c : O.{w}) := ω^m * b + c

theorem primero {m b c z y : O.{w}} (h : c < ω^m) (lt : b < z) :
    pareja m b c < pareja m z y := by
  have u : ω^m * b + c < ω^m * (b+1) := by
    rw [mul_add,mul_one];exact (add_lt_add_iff_left _).mpr h
  have v : b+1 ≤ z := by rw [← Order.succ_eq_add_one];exact Order.succ_le_of_lt lt
  exact u.trans_le ((mul_le_mul_right v _).trans le_self_add)

theorem acotar_par {m b c : O.{w}} (h : c < ω^m) (lt : b < ω^a) :
    pareja m b c < ω^(m+a) := by
  have e := primero (y:=0) h lt
  simpa only [pareja,add_zero,opow_add] using e

def puesto : List B → O.{w}
  | [] => 0
  | x::l => pareja (a*l.length) (M.ind x) (puesto l)

theorem puesto_cota (l : List B) : puesto M l < ω^(a*l.length) := by
  induction l with
  | nil => exact opow_pos _ omega0_pos
  | cons x l ih =>
    rw [puesto,List.length_cons,Nat.cast_succ,mul_add,mul_one]
    exact acotar_par ih (M.acotada _)

theorem puesto_mono {l t : List B} (n : l.length=t.length) (h : List.Lex s l t) :
    puesto M l < puesto M t := by
  induction h with
  | nil => simp at n
  | rel lt =>
    simp only [List.length_cons,Nat.succ.injEq] at n
    rw [puesto,puesto,n]
    exact primero (by rw [← n];exact puesto_cota M _) (M.orden _ _ lt)
  | cons _ ih =>
    simp only [List.length_cons,Nat.succ.injEq] at n
    rw [puesto,puesto,n,pareja,pareja,add_lt_add_iff_left]
    exact ih n

def por_longitud (s : B → B → Prop) (l t : List B) :=
  l.length < t.length ∨ (l.length = t.length ∧ List.Lex s l t)

/-- Las tuplas físicas del juego son las de longitud M+1, M≥1.
Permitir las longitudes más pequeñas conserva las cotas superiores. -/
def ordinaria (M : Medida B s (ω^d)) : Escala (List B) (por_longitud s) (d+1) where
  nombre := List.length
  cota n := (ω^d) * n
  codigo := puesto M
  menor n := by
    rw [opow_add,opow_one]
    exact mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (opow_pos _ omega0_pos)
  cabe := puesto_cota M
  orden _ _ h := h.imp_right fun z => ⟨z.1,puesto_mono M z.1 z.2⟩

end Finitas
end Particion592.Modelos
#print axioms Particion592.Modelos.Escala.normalizada
#print axioms Particion592.Modelos.ordinaria
