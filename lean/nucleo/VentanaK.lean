import DirectasK
import LadosK

/-!
# Exportar una parte pequeña del banco base

Para comprobar la concatenación de los dominios solo se usan los primeros
estados. Se da una tabla de consulta compacta y se comprueba contra el
banco usando la transposición de planos.
-/
namespace Particion592.Nucleo

structure Ventana where
  m : Nat
  datos : Terna

def Ventana.incluye (v : Ventana) (q : Nat) := decide ((q >>> 1)<tam v.m)
def Ventana.salto (v : Ventana) (q h : Nat) :=
  campo (v.datos.vez h) (q >>> 1) ^^^ (q &&& 1)

def Fidedigna (v : Ventana) (A : Mundo) :=
  ∀ q, v.incluye q → ∀ h, 1≤h → h≤3 → v.salto q h=A.salto q h

def recorte (A : Mundo) (v : Ventana) (h : Nat) :=
  franja A.n (tam v.m) 0 28
    (parte A.n (A.w*(h-1)) A.w (corte A.n (3*A.w) (A.banco 0)))

def revisaVentana (A : Mundo) (v : Ventana) :=
  A.w==28 && tam v.m≤A.n && ordenado v.m 5 &&
  tresVeces (fun h => empaquetaFilas v.m (tam v.m) (recorte A v h)==v.datos.vez h)

variable {A : Mundo} {v : Ventana} {q h : Nat}

theorem fidedigna (e : revisaVentana A v) : Fidedigna v A := by
  intro q r h lo hi
  obtain ⟨c,g⟩ := Bool.and_eq_true_iff.mp e
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at c
  obtain ⟨⟨w,b⟩,a⟩ := c
  have f := eq_of_beq (para_tres g lo hi)
  have x : q >>> 1<tam v.m := of_decide_eq_true r
  have y := Nat.lt_of_lt_of_le x b
  have y1 : 0+(q >>> 1)<A.n := by simpa using y
  have y2 : q >>> 1<2^A.m := by rwa [← tam_eq]
  have z : (q >>> 1) >>> A.m=0 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt y2]
  have u := del_prefijo a (Nat.le_refl _) x f
  rw [recorte,lee_franja x y1,Nat.zero_add,leer_parte y,leer_corte y] at u
  have k : ∀ s d, zona d A.w s < 2^28 := by
    intro s d
    rw [← w];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [Nat.mod_eq_of_lt (k _ _),Nat.mod_eq_of_lt (Nat.lt_trans (k _ _)
    (by decide : 2^28<2^32))] at u
  rw [Ventana.salto,Mundo.salto,Mundo.bruto,Nat.mod_eq_of_lt y2,z,u]

end Particion592.Nucleo
#print axioms Particion592.Nucleo.fidedigna
