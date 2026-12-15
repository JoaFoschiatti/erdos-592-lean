import Familias

/-!
# Exponentes de la lista de tareas seleccionadas que quedan por abrir

Una etapa consume exactamente una hoja. En la prueba escrita se multiplican
los factores en orden inverso. Aquí se trabaja con los exponentes de base ω.
-/

noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w u v

inductive Tarea where
  | hoja
  | ordinaria (hijo : Tarea)
  | lista (hijo : Tarea) (reserva : Ordinal.{w})

namespace Tarea
abbrev O := Ordinal.{w}

def coste : Tarea.{w} → O.{w}
  | .hoja => 1
  | .ordinaria h => coste h * ω
  | .lista h r => coste h * r

def suma : List Tarea.{w} → O.{w}
  | [] => 0
  | a::t => suma t + a.coste

variable {a b : O.{w}} {x : Tarea.{w}} {l s t : List Tarea.{w}}

theorem repeticion (l : List Tarea.{w}) (x : Tarea.{w}) (n : ℕ) :
    suma (List.replicate n x ++ l) = suma l + x.coste * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,suma,ih,Nat.cast_succ,mul_add,mul_one,add_assoc]

/-- Se permite suprimir una tarea de coste cero. En las listas del artículo
es la terminación de la operación de reserva cero. -/
inductive Paso : List Tarea.{w} → List Tarea.{w} → Prop where
  | fin {t : List Tarea.{w}} : Paso (.hoja::t) t
  | omitir {h : Tarea.{w}} {l t : List Tarea.{w}} :
      h.coste = 0 → Paso l t → Paso (h::l) t
  | simple {h : Tarea.{w}} {l t : List Tarea.{w}} {n : ℕ} :
      Paso (h::(List.replicate n h ++ l)) t → Paso (.ordinaria h :: l) t
  | variableL {h : Tarea.{w}} {l t : List Tarea.{w}} {r s : O.{w}} :
      s < r → Paso (h::(.lista h s)::l) t → Paso ((.lista h r)::l) t

theorem Paso.disminuye (q : Paso l t) : suma t < suma l := by
  induction q with
  | fin => rw [suma,coste,← Order.succ_eq_add_one];exact Order.lt_succ _
  | omitir h _ ih => rwa [suma,h,add_zero]
  | @simple h l t n _ ih =>
    rw [suma,repeticion,add_assoc] at ih
    have e : h.coste * ((n:O) + 1) = h.coste * n + h.coste := by rw [mul_add,mul_one]
    rw [← e] at ih
    rw [suma,coste]
    apply ih.trans_le
    apply add_le_add_right
    have lt := natCast_lt_omega0 (n+1)
    rw [Nat.cast_succ] at lt
    exact mul_le_mul_right lt.le _
  | @variableL h l t r s lt _ ih =>
    rw [suma,suma,coste,add_assoc] at ih
    have e : h.coste * (s+1) = h.coste * s + h.coste := by rw [mul_add,mul_one]
    rw [← e] at ih
    rw [suma,coste]
    apply ih.trans_le
    have v := Order.succ_le_of_lt lt
    rw [Order.succ_eq_add_one] at v
    exact add_le_add_right (mul_le_mul_right v _) _

private theorem cabe (h : Tarea.{w}) (l : List Tarea.{w}) (pos : 0 < h.coste)
    (lt : b < suma (h::l)) : ∃ t, Paso (h::l) t ∧ b ≤ suma t := by
  induction h generalizing l with
  | hoja =>
    rw [suma,coste,← Order.succ_eq_add_one] at lt
    exact ⟨_,.fin,Order.le_of_lt_succ lt⟩
  | ordinaria h ih =>
    rw [coste] at pos
    rw [suma,coste] at lt
    have hpos : 0 < h.coste := by
      by_contra! q
      rw [nonpos_iff_eq_zero.mp q,zero_mul] at pos
      exact lt_irrefl _ pos
    obtain ⟨d,hd,bh⟩ := (Ordinal.lt_add_iff pos.ne').mp lt
    obtain ⟨v,hv,dv⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp hd
    obtain ⟨n,rfl⟩ := lt_omega0.mp hv
    cases n with
    | zero => simp at dv
    | succ n =>
      have q : b < suma (h :: (List.replicate n h ++ l)) := by
        rw [suma,repeticion,add_assoc]
        rw [Nat.cast_succ,mul_add,mul_one] at dv
        exact bh.trans_lt ((add_lt_add_iff_left _).mpr dv)
      obtain ⟨t,hp,z⟩ := ih _ hpos q
      exact ⟨t,.simple hp,z⟩
  | lista h r ih =>
    rw [coste] at pos
    rw [suma,coste] at lt
    have hpos : 0 < h.coste := by
      by_contra! q
      rw [nonpos_iff_eq_zero.mp q,zero_mul] at pos
      exact lt_irrefl _ pos
    obtain ⟨d,hd,bh⟩ := (Ordinal.lt_add_iff pos.ne').mp lt
    have hq := (lt_mul_iff_div_lt hpos.ne').mp hd
    let s := d/h.coste
    have dv : d < h.coste * (s+1) := by
      apply (lt_mul_iff_div_lt hpos.ne').mpr
      rw [← Order.succ_eq_add_one]
      exact Order.lt_succ s
    have q : b < suma (h :: .lista h s :: l) := by
      rw [suma,suma,coste,add_assoc]
      rw [mul_add,mul_one] at dv
      exact bh.trans_lt ((add_lt_add_iff_left _).mpr dv)
    obtain ⟨t,hp,z⟩ := ih _ hpos q
    exact ⟨t,.variableL hq hp,z⟩

theorem disponibles (lt : b < suma l) : ∃ t, Paso l t ∧ b ≤ suma t := by
  induction l with
  | nil => exact (not_lt_zero (a:=b) lt).elim
  | cons h l ih =>
    rcases eq_or_ne h.coste 0 with f|f
    · rw [suma,f,add_zero] at lt
      obtain ⟨t,p,q⟩ := ih lt
      exact ⟨t,.omitir f p,q⟩
    exact cabe h l (pos_iff_ne_zero.mpr f) lt

def elevar (h : Tarea.{w}) (a : O.{w}) := if a=1 then ordinaria h else lista h a

theorem elevar_coste (hx : x.coste = ω^b) (ha : a=1 ∨ ω^a=a) :
    (elevar x a).coste = ω^(b+a) := by
  rw [elevar,opow_add]
  split
  · next h => rw [h,coste,hx,opow_one]
  · next h => rw [coste,hx,ha.resolve_left h]

def trabajo (a b c : O.{w}) := [((hoja.elevar a).elevar b).elevar c]

theorem trabajo_suma {c : O.{w}} (ha : a=1 ∨ ω^a=a) (hb : b=1 ∨ ω^b=b)
    (hc : c=1 ∨ ω^c=c) : suma (trabajo a b c) = ω^(a+b+c) := by
  have h : hoja.coste = ω^(0:O.{w}) := by rw [coste,opow_zero]
  have q := elevar_coste h ha
  rw [zero_add] at q
  rw [trabajo,suma,suma,zero_add]
  exact elevar_coste (elevar_coste q hb) hc

end Tarea
end Particion592.Rangos
#print axioms Particion592.Rangos.Tarea.disponibles
#print axioms Particion592.Rangos.Tarea.trabajo_suma
