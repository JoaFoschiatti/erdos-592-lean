import DesdeK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def baseL : Mundo := tomaMundo% "datos/L7.mundo"
noncomputable def columnas : Cabecera := tomaCabecera% "datos/L7.cab"
def bancosL : Nat := 6

private noncomputable def lG1 : Grupo := tomaGrupo% "datos/L7-1.serie"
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

private noncomputable def lR1_0 : Coleccion ReglaLocal := tomaTramo% "datos/L7-1-0.lc"
private theorem lR1_0ok : lR1_0.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_0) := locales (lS1 z) lR1_0ok

private noncomputable def lR1_1 : Coleccion ReglaLocal := tomaTramo% "datos/L7-1-1.lc"
private theorem lR1_1ok : lR1_1.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_1) := locales (lS1 z) lR1_1ok

private noncomputable def lR1_2 : Coleccion ReglaLocal := tomaTramo% "datos/L7-1-2.lc"
private theorem lR1_2ok : lR1_2.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_2) := locales (lS1 z) lR1_2ok

private noncomputable def lR1_3 : Coleccion ReglaLocal := tomaTramo% "datos/L7-1-3.lc"
private theorem lR1_3ok : lR1_3.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_3ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_3) := locales (lS1 z) lR1_3ok

private noncomputable def lR1_4 : Coleccion ReglaLocal := tomaTramo% "datos/L7-1-4.lc"
private theorem lR1_4ok : lR1_4.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_4ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_4) := locales (lS1 z) lR1_4ok

private noncomputable def lR1_5 : Coleccion ReglaLocal := tomaTramo% "datos/L7-1-5.lc"
private theorem lR1_5ok : lR1_5.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_5ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_5) := locales (lS1 z) lR1_5ok

private noncomputable def lR1_6 : Coleccion ReglaLocal := tomaTramo% "datos/L7-1-6.lc"
private theorem lR1_6ok : lR1_6.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_6ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_6) := locales (lS1 z) lR1_6ok

private noncomputable def lR1_7 : Coleccion ReglaLocal := tomaTramo% "datos/L7-1-7.lc"
private theorem lR1_7ok : lR1_7.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_7ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_7) := locales (lS1 z) lR1_7ok

private noncomputable def lR1_8 : Coleccion ReglaLocal := tomaTramo% "datos/L7-1-8.lc"
private theorem lR1_8ok : lR1_8.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_8ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_8) := locales (lS1 z) lR1_8ok

private noncomputable def lG2 : Grupo := tomaGrupo% "datos/L7-2.serie"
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

private noncomputable def lR2_0 : Coleccion ReglaLocal := tomaTramo% "datos/L7-2-0.lc"
private theorem lR2_0ok : lR2_0.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_0) := locales (lS2 z) lR2_0ok

private noncomputable def lR2_1 : Coleccion ReglaLocal := tomaTramo% "datos/L7-2-1.lc"
private theorem lR2_1ok : lR2_1.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_1) := locales (lS2 z) lR2_1ok

private noncomputable def lR2_2 : Coleccion ReglaLocal := tomaTramo% "datos/L7-2-2.lc"
private theorem lR2_2ok : lR2_2.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_2) := locales (lS2 z) lR2_2ok

private noncomputable def lR2_3 : Coleccion ReglaLocal := tomaTramo% "datos/L7-2-3.lc"
private theorem lR2_3ok : lR2_3.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_3ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_3) := locales (lS2 z) lR2_3ok

private noncomputable def lG3 : Grupo := tomaGrupo% "datos/L7-3.serie"
private theorem lG3f0 : lG3.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG3f1 : buscar baseL lG3.b lG3.mascara lG3.t.a lG3.d.a lG3.a := by decide +kernel
private theorem lG3f2 : buscar baseL lG3.b lG3.mascara lG3.t.b lG3.d.b lG3.l := by decide +kernel
private theorem lG3f3 : buscar baseL lG3.b lG3.mascara lG3.t.c lG3.d.c lG3.c := by decide +kernel
private theorem lG3f4 : enlaza baseL lG3.t lG3.d 1 lG3.u := by decide +kernel
private theorem lG3f5 : enlaza baseL lG3.t lG3.d 2 lG3.v := by decide +kernel
private theorem lG3f6 : enlaza baseL lG3.t lG3.d 3 lG3.w := by decide +kernel
private theorem lG3f7 : exporta baseL lG3.k lG3.t lG3.p := by decide +kernel
private theorem sellolG3 : Certifica baseL lG3 :=
  ⟨lG3f0,lG3f1,lG3f2,lG3f3,lG3f4,lG3f5,lG3f6,lG3f7⟩
private theorem lS3 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG3.k lG3.p := sellolG3.ampliar (z.en (by decide +kernel))

private noncomputable def lR3_0 : Coleccion ReglaLocal := tomaTramo% "datos/L7-3-0.lc"
private theorem lR3_0ok : lR3_0.todas (comprobarLocal columnas lG3.k lG3.p) := by decide +kernel
private theorem lR3_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR3_0) := locales (lS3 z) lR3_0ok

private noncomputable def lR3_1 : Coleccion ReglaLocal := tomaTramo% "datos/L7-3-1.lc"
private theorem lR3_1ok : lR3_1.todas (comprobarLocal columnas lG3.k lG3.p) := by decide +kernel
private theorem lR3_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR3_1) := locales (lS3 z) lR3_1ok

private noncomputable def lR3_2 : Coleccion ReglaLocal := tomaTramo% "datos/L7-3-2.lc"
private theorem lR3_2ok : lR3_2.todas (comprobarLocal columnas lG3.k lG3.p) := by decide +kernel
private theorem lR3_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR3_2) := locales (lS3 z) lR3_2ok

private noncomputable def lR3_3 : Coleccion ReglaLocal := tomaTramo% "datos/L7-3-3.lc"
private theorem lR3_3ok : lR3_3.todas (comprobarLocal columnas lG3.k lG3.p) := by decide +kernel
private theorem lR3_3ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR3_3) := locales (lS3 z) lR3_3ok

private noncomputable def lG4 : Grupo := tomaGrupo% "datos/L7-4.serie"
private theorem lG4f0 : lG4.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG4f1 : buscar baseL lG4.b lG4.mascara lG4.t.a lG4.d.a lG4.a := by decide +kernel
private theorem lG4f2 : buscar baseL lG4.b lG4.mascara lG4.t.b lG4.d.b lG4.l := by decide +kernel
private theorem lG4f3 : buscar baseL lG4.b lG4.mascara lG4.t.c lG4.d.c lG4.c := by decide +kernel
private theorem lG4f4 : enlaza baseL lG4.t lG4.d 1 lG4.u := by decide +kernel
private theorem lG4f5 : enlaza baseL lG4.t lG4.d 2 lG4.v := by decide +kernel
private theorem lG4f6 : enlaza baseL lG4.t lG4.d 3 lG4.w := by decide +kernel
private theorem lG4f7 : exporta baseL lG4.k lG4.t lG4.p := by decide +kernel
private theorem sellolG4 : Certifica baseL lG4 :=
  ⟨lG4f0,lG4f1,lG4f2,lG4f3,lG4f4,lG4f5,lG4f6,lG4f7⟩
private theorem lS4 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG4.k lG4.p := sellolG4.ampliar (z.en (by decide +kernel))

private noncomputable def lR4_0 : Coleccion ReglaLocal := tomaTramo% "datos/L7-4-0.lc"
private theorem lR4_0ok : lR4_0.todas (comprobarLocal columnas lG4.k lG4.p) := by decide +kernel
private theorem lR4_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR4_0) := locales (lS4 z) lR4_0ok

private noncomputable def lR4_1 : Coleccion ReglaLocal := tomaTramo% "datos/L7-4-1.lc"
private theorem lR4_1ok : lR4_1.todas (comprobarLocal columnas lG4.k lG4.p) := by decide +kernel
private theorem lR4_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR4_1) := locales (lS4 z) lR4_1ok

private noncomputable def lR4_2 : Coleccion ReglaLocal := tomaTramo% "datos/L7-4-2.lc"
private theorem lR4_2ok : lR4_2.todas (comprobarLocal columnas lG4.k lG4.p) := by decide +kernel
private theorem lR4_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR4_2) := locales (lS4 z) lR4_2ok

private noncomputable def lG5 : Grupo := tomaGrupo% "datos/L7-5.serie"
private theorem lG5f0 : lG5.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG5f1 : buscar baseL lG5.b lG5.mascara lG5.t.a lG5.d.a lG5.a := by decide +kernel
private theorem lG5f2 : buscar baseL lG5.b lG5.mascara lG5.t.b lG5.d.b lG5.l := by decide +kernel
private theorem lG5f3 : buscar baseL lG5.b lG5.mascara lG5.t.c lG5.d.c lG5.c := by decide +kernel
private theorem lG5f4 : enlaza baseL lG5.t lG5.d 1 lG5.u := by decide +kernel
private theorem lG5f5 : enlaza baseL lG5.t lG5.d 2 lG5.v := by decide +kernel
private theorem lG5f6 : enlaza baseL lG5.t lG5.d 3 lG5.w := by decide +kernel
private theorem lG5f7 : exporta baseL lG5.k lG5.t lG5.p := by decide +kernel
private theorem sellolG5 : Certifica baseL lG5 :=
  ⟨lG5f0,lG5f1,lG5f2,lG5f3,lG5f4,lG5f5,lG5f6,lG5f7⟩
private theorem lS5 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG5.k lG5.p := sellolG5.ampliar (z.en (by decide +kernel))

private noncomputable def lR5_0 : Coleccion ReglaLocal := tomaTramo% "datos/L7-5-0.lc"
private theorem lR5_0ok : lR5_0.todas (comprobarLocal columnas lG5.k lG5.p) := by decide +kernel
private theorem lR5_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR5_0) := locales (lS5 z) lR5_0ok

private noncomputable def lR5_1 : Coleccion ReglaLocal := tomaTramo% "datos/L7-5-1.lc"
private theorem lR5_1ok : lR5_1.todas (comprobarLocal columnas lG5.k lG5.p) := by decide +kernel
private theorem lR5_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR5_1) := locales (lS5 z) lR5_1ok

private noncomputable def lR5_2 : Coleccion ReglaLocal := tomaTramo% "datos/L7-5-2.lc"
private theorem lR5_2ok : lR5_2.todas (comprobarLocal columnas lG5.k lG5.p) := by decide +kernel
private theorem lR5_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR5_2) := locales (lS5 z) lR5_2ok

private noncomputable def lG6 : Grupo := tomaGrupo% "datos/L7-6.serie"
private theorem lG6f0 : lG6.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG6f1 : buscar baseL lG6.b lG6.mascara lG6.t.a lG6.d.a lG6.a := by decide +kernel
private theorem lG6f2 : buscar baseL lG6.b lG6.mascara lG6.t.b lG6.d.b lG6.l := by decide +kernel
private theorem lG6f3 : buscar baseL lG6.b lG6.mascara lG6.t.c lG6.d.c lG6.c := by decide +kernel
private theorem lG6f4 : enlaza baseL lG6.t lG6.d 1 lG6.u := by decide +kernel
private theorem lG6f5 : enlaza baseL lG6.t lG6.d 2 lG6.v := by decide +kernel
private theorem lG6f6 : enlaza baseL lG6.t lG6.d 3 lG6.w := by decide +kernel
private theorem lG6f7 : exporta baseL lG6.k lG6.t lG6.p := by decide +kernel
private theorem sellolG6 : Certifica baseL lG6 :=
  ⟨lG6f0,lG6f1,lG6f2,lG6f3,lG6f4,lG6f5,lG6f6,lG6f7⟩
private theorem lS6 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG6.k lG6.p := sellolG6.ampliar (z.en (by decide +kernel))

private noncomputable def lR6_0 : Coleccion ReglaLocal := tomaTramo% "datos/L7-6-0.lc"
private theorem lR6_0ok : lR6_0.todas (comprobarLocal columnas lG6.k lG6.p) := by decide +kernel
private theorem lR6_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR6_0) := locales (lS6 z) lR6_0ok

noncomputable def bancoL : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR1_0) (Coleccion.rama (bancoLocal lR1_1) (bancoLocal lR1_2))) (Coleccion.rama (bancoLocal lR1_3) (Coleccion.rama (bancoLocal lR1_4) (bancoLocal lR1_5)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR1_6) (Coleccion.rama (bancoLocal lR1_7) (bancoLocal lR1_8))) (Coleccion.rama (bancoLocal lR2_0) (Coleccion.rama (bancoLocal lR2_1) (bancoLocal lR2_2))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR2_3) (Coleccion.rama (bancoLocal lR3_0) (bancoLocal lR3_1))) (Coleccion.rama (bancoLocal lR3_2) (Coleccion.rama (bancoLocal lR3_3) (bancoLocal lR4_0)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR4_1) (Coleccion.rama (bancoLocal lR4_2) (bancoLocal lR5_0))) (Coleccion.rama (bancoLocal lR5_1) (Coleccion.rama (bancoLocal lR5_2) (bancoLocal lR6_0))))))

theorem acreditaL {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) bancoL :=
  (acreditar (acreditar (acreditar (acreditar (lR1_0ac z) (acreditar (lR1_1ac z) (lR1_2ac z))) (acreditar (lR1_3ac z) (acreditar (lR1_4ac z) (lR1_5ac z)))) (acreditar (acreditar (lR1_6ac z) (acreditar (lR1_7ac z) (lR1_8ac z))) (acreditar (lR2_0ac z) (acreditar (lR2_1ac z) (lR2_2ac z))))) (acreditar (acreditar (acreditar (lR2_3ac z) (acreditar (lR3_0ac z) (lR3_1ac z))) (acreditar (lR3_2ac z) (acreditar (lR3_3ac z) (lR4_0ac z)))) (acreditar (acreditar (lR4_1ac z) (acreditar (lR4_2ac z) (lR5_0ac z))) (acreditar (lR5_1ac z) (acreditar (lR5_2ac z) (lR6_0ac z))))))

#print axioms acreditaL

end Particion592.Nucleo.Caso7
