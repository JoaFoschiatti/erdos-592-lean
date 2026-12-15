import Operadores

/-!
# El operador elemental

La repetición libre multiplica el rango por ω. Al pasar por un hijo
único se conserva el rango original. Las dos modalidades usan el
mismo orden de llegada.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion.Espina
open Proceso Reflejo Tuplas

variable {M X : Type} {μ : Ultrafilter X} {U : Ultrafilter ℕ} {u : M → ℕ}
  {r : X → X → Prop} {f : X → ℕ} {a : Ord} {p : Proceso X}

theorem unico_aporta (lib : U.toFilter ≤ atTop) (e : Libre μ r f)
    (ha : 0<a) (z : Usa μ r a p) :
    Aporta (padron U μ) (Modelos.por_longitud r) List.length a (unicoFisico U μ p) := by
  intro X s S D V b k largo caja
  have pos : 0 < b+a := ha.trans_le le_add_self
  refine ⟨fun u => (pos.ne' u).elim,Tramos.por_dentro (caja.dividir (fun _ _ t => .inl t)) ?_⟩
  intro c lt N P h r0
  let R := {t | P ((fila μ p (distribuir t)).ligar k)}
  let W := {m | V ∈ serie μ (m+1)}
  have hr : R ∈ serie U (1+1) := h.pide r0
  have hw : W ∈ U := largo
  obtain ⟨j,m,len,big,ok,t,w⟩ := indice_grande lib _ N hr hw
  rw [show j++[m] ∈ R ↔ P ((fila μ p (distribuir (j++[m]))).ligar k) from Iff.rfl,
    distribuir_eq] at t
  refine ⟨m+1,Nat.lt_succ_of_lt big,_,lt,le_rfl,_,t,?_⟩
  have v := usa_fila z e (plazas (m+1) 0 j)
  rw [plazas_largo,cuenta_plazas ok,len,Nat.cast_one,mul_one] at v
  apply v (V:=V ∩ {l | l.length=m+1}) (D:=D) (inter_mem w (largo_serie μ _))
  refine ⟨?_,?_,fun _ g => caja.vale _ g.1⟩
  · intro x hx y hy
    exact ⟨x,hx.1,hx.2,hy⟩
  intro x hx y hy d
  exact caja.orden _ hx.1 _ hy.1 (.inr ⟨Eq.trans hx.2 (Eq.symm hy.2),d⟩)

theorem transmite_unico (U : Ultrafilter ℕ) (t : p.transmite μ) :
    (unicoFisico U μ p).transmite (padron U μ) := by
  intro P h
  have q : (abrir U μ p).cumple P := transmite_abrir U t _ h
  exact q 0

def Base.filas (A : Base) : Base where
  V := List A.V
  r := Modelos.por_longitud A.r
  total := A.total.por_longitud
  U := padron Modelos.semillas A.U
  f := List.length
  libre := abrir_libre Modelos.libre _ _

def filaSimple (A : Base) (u : M → ℕ) : Operador A A.filas u 0 false where
  produce p := mono Modelos.semillas A.U p
  lee _ _ x := pasa Modelos.semillas A.U x
  normal h := ⟨cuenta_mono _ _ h.cuenta,by
    erw [borrar_mono]
    exact transmite_unico _ h.transmite⟩
  eleva := by
    intro p a pos h
    unfold Base.alto at *
    erw [borrar_mono,opow_zero,mul_one]
    exact unico_aporta Modelos.libre A.libre pos h.usa
  zona _ _ _ := rfl
  valida _ h _ := avanza_blanca _ h
  proy h d t := paso_unico Modelos.libre h.transmite d t

def filaCompleta (A : Base) (u : M → ℕ) : Operador A A.filas u 1 true where
  produce p := multi Modelos.semillas A.U p
  lee p s x := marcoFila Modelos.semillas A.U p s x
  normal h := ⟨cuenta_multi _ _ h.cuenta,by
    erw [borrar_multi]
    exact transmite_abrir _ h.transmite⟩
  eleva := by
    intro p a pos h
    unfold Base.alto at *
    erw [borrar_multi,opow_one]
    exact abrir_aporta Modelos.libre A.libre pos h.usa
  zona _ _ _ := rfl
  valida g h s := marco_valido _ g.transmite s h
  proy h d t := proyecta_marco Modelos.libre h.transmite h.cuenta d t

def escalon (A : Base) (u : M → ℕ) : Simple A A.filas u 1 where
  uno := filaSimple A u
  todos := filaCompleta A u
  paso _ _ h := sola Modelos.libre h
  unoMuchos g _ h m := con_entrada Modelos.libre g.transmite h m

def escalonDoble (A : Base) (u : M → ℕ) : Completo A A.filas u 1 where
  op := filaCompleta A u
  dos g h q m n := dos_entradas Modelos.libre g.transmite h.transmite q m n

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.escalonDoble
