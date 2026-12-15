import DesdeK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso9
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def baseL : Mundo := tomaMundo% "datos/L9.mundo"
noncomputable def columnas : Cabecera := tomaCabecera% "datos/L9.cab"
def bancosL : Nat := 2

private noncomputable def lG1 : Grupo := tomaGrupo% "datos/L9-1.serie"
private theorem lG1f0 : lG1.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG1f1 : buscar baseL lG1.b lG1.mascara lG1.t.a lG1.d.a lG1.a := by decide +kernel
private theorem lG1f2 : buscar baseL lG1.b lG1.mascara lG1.t.b lG1.d.b lG1.l := by decide +kernel
private theorem lG1f3 : buscar baseL lG1.b lG1.mascara lG1.t.c lG1.d.c lG1.c := by decide +kernel
private theorem lG1f4 : enlaza baseL lG1.t lG1.d 1 lG1.u := by decide +kernel
private theorem lG1f5 : enlaza baseL lG1.t lG1.d 2 lG1.v := by decide +kernel
private theorem lG1f6 : enlaza baseL lG1.t lG1.d 3 lG1.w := by decide +kernel
private theorem lG1f7 : exporta baseL lG1.k lG1.t lG1.p := by decide +kernel
private theorem sellolG1 : Certifica baseL lG1 :=
  ⟨lG1f0,lG1f1,lG1f2,lG1f3,lG1f4,lG1f5,lG1f6,lG1f7⟩
private theorem lS1 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG1.k lG1.p := sellolG1.ampliar (z.en (by decide +kernel))

private noncomputable def lR1_0 : Coleccion ReglaLocal := tomaTramo% "datos/L9-1-0.lc"
private theorem lR1_0ok : lR1_0.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_0) := locales (lS1 z) lR1_0ok

private noncomputable def lR1_1 : Coleccion ReglaLocal := tomaTramo% "datos/L9-1-1.lc"
private theorem lR1_1ok : lR1_1.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_1) := locales (lS1 z) lR1_1ok

private noncomputable def lR1_2 : Coleccion ReglaLocal := tomaTramo% "datos/L9-1-2.lc"
private theorem lR1_2ok : lR1_2.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_2) := locales (lS1 z) lR1_2ok

private noncomputable def lG2 : Grupo := tomaGrupo% "datos/L9-2.serie"
private theorem lG2f0 : lG2.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG2f1 : buscar baseL lG2.b lG2.mascara lG2.t.a lG2.d.a lG2.a := by decide +kernel
private theorem lG2f2 : buscar baseL lG2.b lG2.mascara lG2.t.b lG2.d.b lG2.l := by decide +kernel
private theorem lG2f3 : buscar baseL lG2.b lG2.mascara lG2.t.c lG2.d.c lG2.c := by decide +kernel
private theorem lG2f4 : enlaza baseL lG2.t lG2.d 1 lG2.u := by decide +kernel
private theorem lG2f5 : enlaza baseL lG2.t lG2.d 2 lG2.v := by decide +kernel
private theorem lG2f6 : enlaza baseL lG2.t lG2.d 3 lG2.w := by decide +kernel
private theorem lG2f7 : exporta baseL lG2.k lG2.t lG2.p := by decide +kernel
private theorem sellolG2 : Certifica baseL lG2 :=
  ⟨lG2f0,lG2f1,lG2f2,lG2f3,lG2f4,lG2f5,lG2f6,lG2f7⟩
private theorem lS2 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG2.k lG2.p := sellolG2.ampliar (z.en (by decide +kernel))

private noncomputable def lR2_0 : Coleccion ReglaLocal := tomaTramo% "datos/L9-2-0.lc"
private theorem lR2_0ok : lR2_0.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_0) := locales (lS2 z) lR2_0ok

noncomputable def bancoL : Banco := (Coleccion.rama (Coleccion.rama (bancoLocal lR1_0) (bancoLocal lR1_1)) (Coleccion.rama (bancoLocal lR1_2) (bancoLocal lR2_0)))

theorem acreditaL {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) bancoL :=
  (acreditar (acreditar (lR1_0ac z) (lR1_1ac z)) (acreditar (lR1_2ac z) (lR2_0ac z)))

#print axioms acreditaL

end Particion592.Nucleo.Caso9
