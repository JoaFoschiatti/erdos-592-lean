import Listas

/-!
# Posición ordinal de una lista con residuo

En una cabecera fija n, se compara primero el hijo y después la lista
restante. Cada bloque cabe en una potencia menor de ω y puede emplearse
en la normalización, incluso al iterar operaciones de los dos tipos.
-/

noncomputable section
open Set Ordinal Filter
open scoped Ordinal

namespace Particion592.Modelos.Escalera
universe u
variable {e a d : Ord} {B : Type u} {s : B → B → Prop}
variable (D : Escalera e) (M : Medida B s a)

def exponente (a r : Ord) (n : ℕ) := (a+1)*D.f r n+a

theorem exponente_lt {r : Ord} (hr : 0<r) (le : r ≤ e) (n : ℕ) :
    D.exponente a r n < (a+1)*r := by
  have lt := D.baja _ hr le n
  have u : D.f r n+1 ≤ r := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt lt
  have l : a < a+1 := by rw [← Order.succ_eq_add_one];exact Order.lt_succ _
  apply lt_of_lt_of_le _ (mul_le_mul_right u _)
  rw [mul_add,mul_one]
  exact (add_lt_add_iff_left _).mpr l

def indice : Ord → List (ℕ × B) → Ord
  | _,[] => 0
  | r,(n,x)::l =>
    inicio (D.exponente a r) n +
      pareja ((a+1)*D.f r n) (M.ind x) (indice (D.f r n) l)

theorem indice_cota {r : Ord} (le : r ≤ e) {l : List (ℕ × B)} (h : D.completa r l) :
    D.indice M r l < ω^((a+1)*r) := by
  induction l generalizing r with
  | nil => exact opow_pos _ omega0_pos
  | cons z l ih =>
    obtain ⟨n,x⟩ := z
    obtain ⟨hr,ht⟩ := h
    have bajo := D.baja _ hr le n
    have b := acotar_par (ih (bajo.le.trans le) ht) (M.acotada x)
    apply isPrincipal_add_omega0_opow
    · exact inicio_cota (D.exponente_lt hr le) n
    exact b.trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (D.exponente_lt hr le n))

def antes (s : B → B → Prop) (x y : ℕ × B) :=
  x.1 < y.1 ∨ (x.1=y.1 ∧ s x.2 y.2)

theorem indice_mono {r : Ord} (le : r ≤ e) {l t : List (ℕ × B)}
    (hl : D.completa r l) (ht : D.completa r t) (h : List.Lex (antes s) l t) :
    D.indice M r l < D.indice M r t := by
  induction h generalizing r with
  | @nil x l =>
    obtain ⟨n,y⟩ := x
    have r0 : r=0 := hl
    exact (ht.1.ne' r0).elim
  | @rel p l q t lt =>
    obtain ⟨n,x⟩ := p
    obtain ⟨m,y⟩ := q
    rw [indice,indice]
    have b := D.indice_cota M ((D.baja _ hl.1 le n).le.trans le) hl.2
    apply en_orden (u:=D.exponente a r) (acotar_par b (M.acotada _))
    change n<m ∨ (n=m ∧ s x y) at lt
    rcases lt with lm|⟨rfl,nx⟩
    · exact Or.inl lm
    exact Or.inr ⟨rfl,primero b (M.orden _ _ nx)⟩
  | @cons z l t _ ih =>
    obtain ⟨n,x⟩ := z
    rw [indice,indice,add_lt_add_iff_left,pareja,pareja,add_lt_add_iff_left]
    exact ih ((D.baja _ hl.1 le n).le.trans le) hl.2 ht.2

def cabecera : List (ℕ × B) → ℕ
  | [] => 0
  | (n,_)::_ => n

def interno : List (ℕ × B) → Ord
  | [] => 0
  | (n,x)::l => pareja ((a+1)*D.f e n) (M.ind x) (D.indice M (D.f e n) l)

theorem interno_cabe {l : List (ℕ × B)} (h : D.completa e l) :
    D.interno M l < ω^(D.exponente a e (cabecera l)) := by
  cases l with
  | nil => exact opow_pos _ omega0_pos
  | cons z l =>
    obtain ⟨n,x⟩ := z
    exact acotar_par (D.indice_cota M (D.baja _ h.1 le_rfl n).le h.2) (M.acotada x)

def compara (D : Escalera e) (s : B → B → Prop) (x y : D.Lista B) : Prop :=
  List.Lex (antes s) x.val y.val

theorem cabecera_orden {l t : List (ℕ × B)} (hl : D.completa e l)
    (ht : D.completa e t) (h : List.Lex (antes s) l t) :
    cabecera l < cabecera t ∨
    (cabecera l=cabecera t ∧ D.interno M l < D.interno M t) := by
  cases h with
  | @nil z t =>
    obtain ⟨n,x⟩ := z
    exact (ht.1.ne' (show e=0 from hl)).elim
  | @rel p l q t lt =>
    obtain ⟨n,x⟩ := p
    obtain ⟨m,y⟩ := q
    change n<m ∨ (n=m ∧ s x y) at lt
    rcases lt with lt|⟨rfl,sub⟩
    · exact Or.inl lt
    exact Or.inr ⟨rfl,primero (D.indice_cota M (D.baja _ hl.1 le_rfl n).le hl.2)
        (M.orden _ _ sub)⟩
  | @cons p l t lt =>
    obtain ⟨n,x⟩ := p
    refine Or.inr ⟨rfl,?_⟩
    rw [interno,interno,pareja,pareja,add_lt_add_iff_left]
    exact D.indice_mono M (D.baja _ hl.1 le_rfl n).le hl.2 ht.2 lt

def epsilon (h : ω^e=e) (M : Medida B s (ω^d)) : Escala (D.Lista B) (D.compara s) (d+e) where
  nombre x := cabecera x.val
  cota := D.exponente (ω^d) e
  codigo x := D.interno M x.val
  menor n := by
    have pos : 0<e := (opow_pos e omega0_pos).trans_eq h
    rw [← cabeceras_epsilon h d]
    exact D.exponente_lt pos le_rfl n
  cabe x := D.interno_cabe M x.property
  orden x y := D.cabecera_orden M x.property y.property

end Particion592.Modelos.Escalera
#print axioms Particion592.Modelos.Escalera.epsilon
