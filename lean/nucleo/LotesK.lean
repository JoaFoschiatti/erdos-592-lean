import PanelK
import ContratoK

/-!
# Consultas simultáneas a la tabla de sufijos

Las cuatro componentes de un nodo se guardan en campos de 28 bits. Se
puede pedir un nodo mediante su número, o solo demostrar que el nodo
propuesto aparece en la tabla.
-/
namespace Particion592.Nucleo
variable {n m i j k x y : Nat} {t s : Nodo} {r : Red}

def Nodo.filaDe (t : Nodo) (n i : Nat) : Nodo :=
  ⟨fila n i t.codigo,fila n i t.cuerpo,fila n i t.una,fila n i t.dos⟩

def Nodo.normal (t : Nodo) (n : Nat) :=
  corte n 28 t.codigo==t.codigo && corte n 28 t.cuerpo==t.cuerpo &&
  corte n 28 t.una==t.una && corte n 28 t.dos==t.dos

structure CabeNodo (x : Nodo) : Prop where
  codigo : x.codigo < 2^28
  cuerpo : x.cuerpo < 2^28
  una : x.una < 2^28
  dos : x.dos < 2^28

theorem cabe_nodo (e : t.normal n) (hi : i<n) : CabeNodo (t.filaDe n i) := by
  simp only [Nodo.normal,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := e
  exact ⟨ancho_columna hi a,ancho_columna hi b,ancho_columna hi c,ancho_columna hi d⟩

def Nodo.unir (t : Nodo) (n : Nat) :=
  empaquetar n 28 t.codigo (empaquetar n 28 t.cuerpo (empaquetar n 28 t.una t.dos))

theorem nodo_iny (p : t.normal n) (q : s.normal n) (hi : i<n) (hj : j<n)
    (e : fila n i (t.unir n)=fila n j (s.unir n)) :
    t.filaDe n i=s.filaDe n j := by
  have l := cabe_nodo p hi
  have h := cabe_nodo q hj
  simp only [Nodo.unir,leer_empaque hi,leer_empaque hj] at e
  obtain ⟨a,r⟩ := extraer_pareja l.codigo h.codigo e
  obtain ⟨b,r⟩ := extraer_pareja l.cuerpo h.cuerpo r
  obtain ⟨c,d⟩ := extraer_pareja l.una h.una r
  exact Nodo.mk.injEq _ _ _ _ _ _ _ _ |>.mpr ⟨a,b,c,d⟩

def presenteEn (n : Nat) (t s : Nodo) (r : Red) :=
  contiene n 112 (t.unir n) (s.unir n) r

theorem presente_en (p : t.normal n) (q : s.normal n) (hi : i<n)
    (e : presenteEn n t s r) :
    ∃ j<n, t.filaDe n j=s.filaDe n i := by
  obtain ⟨j,hj,h⟩ := contiene_bien e i hi
  exact ⟨j,hj,nodo_iny p q hj hi h.symm⟩

def Nodo.puntero (t : Nodo) (n : Nat) := parte n 12 14 t.codigo

def seguidas (m : Nat) (t s : Nodo) (r : Red) :=
  m≤14 && contiene (tam m) 126
    (empaquetar (tam m) 14 (indices m) (t.unir (tam m)))
    (empaquetar (tam m) 14 (t.puntero (tam m)) (s.unir (tam m))) r

theorem seguida (p : t.normal (tam m)) (q : s.normal (tam m)) (hi : i<tam m)
    (e : seguidas m t s r) :
    t.filaDe (tam m) (t.filaDe (tam m) i).cola=s.filaDe (tam m) i := by
  obtain ⟨h,f⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨j,hj,g⟩ := contiene_bien f i hi
  have le := Nat.pow_le_pow_right (by decide : 0<2) (of_decide_eq_true h)
  rw [tam_eq] at hj
  have j1 := Nat.lt_of_lt_of_le hj le
  rw [← tam_eq] at hj
  rw [leer_empaque hi,leer_empaque hj,leer_indices hj,Nodo.puntero,leer_parte hi] at g
  have y : zona 12 14 (fila (tam m) i t.codigo)<2^14 :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨rfl,v⟩ := extraer_pareja y j1 g
  exact nodo_iny p q hj hi v.symm

/-- Un intervalo de filas de una columna de ancho w. -/
def franja (n m inicio w x : Nat) :=
  apilar m (fun j => (x >>> (n*j+inicio))) w

theorem lee_franja {inicio w : Nat} (hi : i<m) (hj : inicio+i<n) :
    fila m i (franja n m inicio w x) = fila n (inicio+i) x % 2^w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [franja,bit_apilar hi,Nat.testBit_mod_two_pow,cifra hj,Nat.testBit_shiftRight]
  simp only [Nat.add_assoc]

theorem en_corte {w : Nat} (hi : i<n) (e : corte n w x=corte n w y) :
    fila n i x%2^w=fila n i y%2^w := by rw [← leer_corte hi,← leer_corte hi,e]

end Particion592.Nucleo
#print axioms Particion592.Nucleo.seguida
