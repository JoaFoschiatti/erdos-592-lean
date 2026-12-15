import DesdeK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso17
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def baseL : Mundo := tomaMundo% "datos/L17.mundo"
noncomputable def columnas : Cabecera := tomaCabecera% "datos/L17.cab"
def bancosL : Nat := 100

private noncomputable def lG1 : Grupo := tomaGrupo% "datos/L17-1.serie"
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

private noncomputable def lR1_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-1-0.lc"
private theorem lR1_0ok : lR1_0.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_0) := locales (lS1 z) lR1_0ok

private noncomputable def lR1_1 : Coleccion ReglaLocal := tomaTramo% "datos/L17-1-1.lc"
private theorem lR1_1ok : lR1_1.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_1) := locales (lS1 z) lR1_1ok

private noncomputable def lG2 : Grupo := tomaGrupo% "datos/L17-2.serie"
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

private noncomputable def lR2_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-2-0.lc"
private theorem lR2_0ok : lR2_0.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_0) := locales (lS2 z) lR2_0ok

private noncomputable def lG3 : Grupo := tomaGrupo% "datos/L17-3.serie"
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

private noncomputable def lR3_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-3-0.lc"
private theorem lR3_0ok : lR3_0.todas (comprobarLocal columnas lG3.k lG3.p) := by decide +kernel
private theorem lR3_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR3_0) := locales (lS3 z) lR3_0ok

private noncomputable def lG4 : Grupo := tomaGrupo% "datos/L17-4.serie"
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

private noncomputable def lR4_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-4-0.lc"
private theorem lR4_0ok : lR4_0.todas (comprobarLocal columnas lG4.k lG4.p) := by decide +kernel
private theorem lR4_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR4_0) := locales (lS4 z) lR4_0ok

private noncomputable def lG5 : Grupo := tomaGrupo% "datos/L17-5.serie"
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

private noncomputable def lR5_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-5-0.lc"
private theorem lR5_0ok : lR5_0.todas (comprobarLocal columnas lG5.k lG5.p) := by decide +kernel
private theorem lR5_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR5_0) := locales (lS5 z) lR5_0ok

private noncomputable def lG6 : Grupo := tomaGrupo% "datos/L17-6.serie"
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

private noncomputable def lR6_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-6-0.lc"
private theorem lR6_0ok : lR6_0.todas (comprobarLocal columnas lG6.k lG6.p) := by decide +kernel
private theorem lR6_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR6_0) := locales (lS6 z) lR6_0ok

private noncomputable def lG7 : Grupo := tomaGrupo% "datos/L17-7.serie"
private theorem lG7f0 : lG7.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG7f1 : buscar baseL lG7.b lG7.mascara lG7.t.a lG7.d.a lG7.a := by decide +kernel
private theorem lG7f2 : buscar baseL lG7.b lG7.mascara lG7.t.b lG7.d.b lG7.l := by decide +kernel
private theorem lG7f3 : buscar baseL lG7.b lG7.mascara lG7.t.c lG7.d.c lG7.c := by decide +kernel
private theorem lG7f4 : enlaza baseL lG7.t lG7.d 1 lG7.u := by decide +kernel
private theorem lG7f5 : enlaza baseL lG7.t lG7.d 2 lG7.v := by decide +kernel
private theorem lG7f6 : enlaza baseL lG7.t lG7.d 3 lG7.w := by decide +kernel
private theorem lG7f7 : exporta baseL lG7.k lG7.t lG7.p := by decide +kernel
private theorem sellolG7 : Certifica baseL lG7 :=
  ⟨lG7f0,lG7f1,lG7f2,lG7f3,lG7f4,lG7f5,lG7f6,lG7f7⟩
private theorem lS7 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG7.k lG7.p := sellolG7.ampliar (z.en (by decide +kernel))

private noncomputable def lR7_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-7-0.lc"
private theorem lR7_0ok : lR7_0.todas (comprobarLocal columnas lG7.k lG7.p) := by decide +kernel
private theorem lR7_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR7_0) := locales (lS7 z) lR7_0ok

private noncomputable def lG8 : Grupo := tomaGrupo% "datos/L17-8.serie"
private theorem lG8f0 : lG8.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG8f1 : buscar baseL lG8.b lG8.mascara lG8.t.a lG8.d.a lG8.a := by decide +kernel
private theorem lG8f2 : buscar baseL lG8.b lG8.mascara lG8.t.b lG8.d.b lG8.l := by decide +kernel
private theorem lG8f3 : buscar baseL lG8.b lG8.mascara lG8.t.c lG8.d.c lG8.c := by decide +kernel
private theorem lG8f4 : enlaza baseL lG8.t lG8.d 1 lG8.u := by decide +kernel
private theorem lG8f5 : enlaza baseL lG8.t lG8.d 2 lG8.v := by decide +kernel
private theorem lG8f6 : enlaza baseL lG8.t lG8.d 3 lG8.w := by decide +kernel
private theorem lG8f7 : exporta baseL lG8.k lG8.t lG8.p := by decide +kernel
private theorem sellolG8 : Certifica baseL lG8 :=
  ⟨lG8f0,lG8f1,lG8f2,lG8f3,lG8f4,lG8f5,lG8f6,lG8f7⟩
private theorem lS8 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG8.k lG8.p := sellolG8.ampliar (z.en (by decide +kernel))

private noncomputable def lR8_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-8-0.lc"
private theorem lR8_0ok : lR8_0.todas (comprobarLocal columnas lG8.k lG8.p) := by decide +kernel
private theorem lR8_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR8_0) := locales (lS8 z) lR8_0ok

private noncomputable def lG9 : Grupo := tomaGrupo% "datos/L17-9.serie"
private theorem lG9f0 : lG9.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG9f1 : buscar baseL lG9.b lG9.mascara lG9.t.a lG9.d.a lG9.a := by decide +kernel
private theorem lG9f2 : buscar baseL lG9.b lG9.mascara lG9.t.b lG9.d.b lG9.l := by decide +kernel
private theorem lG9f3 : buscar baseL lG9.b lG9.mascara lG9.t.c lG9.d.c lG9.c := by decide +kernel
private theorem lG9f4 : enlaza baseL lG9.t lG9.d 1 lG9.u := by decide +kernel
private theorem lG9f5 : enlaza baseL lG9.t lG9.d 2 lG9.v := by decide +kernel
private theorem lG9f6 : enlaza baseL lG9.t lG9.d 3 lG9.w := by decide +kernel
private theorem lG9f7 : exporta baseL lG9.k lG9.t lG9.p := by decide +kernel
private theorem sellolG9 : Certifica baseL lG9 :=
  ⟨lG9f0,lG9f1,lG9f2,lG9f3,lG9f4,lG9f5,lG9f6,lG9f7⟩
private theorem lS9 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG9.k lG9.p := sellolG9.ampliar (z.en (by decide +kernel))

private noncomputable def lR9_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-9-0.lc"
private theorem lR9_0ok : lR9_0.todas (comprobarLocal columnas lG9.k lG9.p) := by decide +kernel
private theorem lR9_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR9_0) := locales (lS9 z) lR9_0ok

private noncomputable def lG10 : Grupo := tomaGrupo% "datos/L17-10.serie"
private theorem lG10f0 : lG10.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG10f1 : buscar baseL lG10.b lG10.mascara lG10.t.a lG10.d.a lG10.a := by decide +kernel
private theorem lG10f2 : buscar baseL lG10.b lG10.mascara lG10.t.b lG10.d.b lG10.l := by decide +kernel
private theorem lG10f3 : buscar baseL lG10.b lG10.mascara lG10.t.c lG10.d.c lG10.c := by decide +kernel
private theorem lG10f4 : enlaza baseL lG10.t lG10.d 1 lG10.u := by decide +kernel
private theorem lG10f5 : enlaza baseL lG10.t lG10.d 2 lG10.v := by decide +kernel
private theorem lG10f6 : enlaza baseL lG10.t lG10.d 3 lG10.w := by decide +kernel
private theorem lG10f7 : exporta baseL lG10.k lG10.t lG10.p := by decide +kernel
private theorem sellolG10 : Certifica baseL lG10 :=
  ⟨lG10f0,lG10f1,lG10f2,lG10f3,lG10f4,lG10f5,lG10f6,lG10f7⟩
private theorem lS10 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG10.k lG10.p := sellolG10.ampliar (z.en (by decide +kernel))

private noncomputable def lR10_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-10-0.lc"
private theorem lR10_0ok : lR10_0.todas (comprobarLocal columnas lG10.k lG10.p) := by decide +kernel
private theorem lR10_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR10_0) := locales (lS10 z) lR10_0ok

private noncomputable def lG11 : Grupo := tomaGrupo% "datos/L17-11.serie"
private theorem lG11f0 : lG11.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG11f1 : buscar baseL lG11.b lG11.mascara lG11.t.a lG11.d.a lG11.a := by decide +kernel
private theorem lG11f2 : buscar baseL lG11.b lG11.mascara lG11.t.b lG11.d.b lG11.l := by decide +kernel
private theorem lG11f3 : buscar baseL lG11.b lG11.mascara lG11.t.c lG11.d.c lG11.c := by decide +kernel
private theorem lG11f4 : enlaza baseL lG11.t lG11.d 1 lG11.u := by decide +kernel
private theorem lG11f5 : enlaza baseL lG11.t lG11.d 2 lG11.v := by decide +kernel
private theorem lG11f6 : enlaza baseL lG11.t lG11.d 3 lG11.w := by decide +kernel
private theorem lG11f7 : exporta baseL lG11.k lG11.t lG11.p := by decide +kernel
private theorem sellolG11 : Certifica baseL lG11 :=
  ⟨lG11f0,lG11f1,lG11f2,lG11f3,lG11f4,lG11f5,lG11f6,lG11f7⟩
private theorem lS11 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG11.k lG11.p := sellolG11.ampliar (z.en (by decide +kernel))

private noncomputable def lR11_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-11-0.lc"
private theorem lR11_0ok : lR11_0.todas (comprobarLocal columnas lG11.k lG11.p) := by decide +kernel
private theorem lR11_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR11_0) := locales (lS11 z) lR11_0ok

private noncomputable def lG12 : Grupo := tomaGrupo% "datos/L17-12.serie"
private theorem lG12f0 : lG12.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG12f1 : buscar baseL lG12.b lG12.mascara lG12.t.a lG12.d.a lG12.a := by decide +kernel
private theorem lG12f2 : buscar baseL lG12.b lG12.mascara lG12.t.b lG12.d.b lG12.l := by decide +kernel
private theorem lG12f3 : buscar baseL lG12.b lG12.mascara lG12.t.c lG12.d.c lG12.c := by decide +kernel
private theorem lG12f4 : enlaza baseL lG12.t lG12.d 1 lG12.u := by decide +kernel
private theorem lG12f5 : enlaza baseL lG12.t lG12.d 2 lG12.v := by decide +kernel
private theorem lG12f6 : enlaza baseL lG12.t lG12.d 3 lG12.w := by decide +kernel
private theorem lG12f7 : exporta baseL lG12.k lG12.t lG12.p := by decide +kernel
private theorem sellolG12 : Certifica baseL lG12 :=
  ⟨lG12f0,lG12f1,lG12f2,lG12f3,lG12f4,lG12f5,lG12f6,lG12f7⟩
private theorem lS12 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG12.k lG12.p := sellolG12.ampliar (z.en (by decide +kernel))

private noncomputable def lR12_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-12-0.lc"
private theorem lR12_0ok : lR12_0.todas (comprobarLocal columnas lG12.k lG12.p) := by decide +kernel
private theorem lR12_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR12_0) := locales (lS12 z) lR12_0ok

private noncomputable def lG13 : Grupo := tomaGrupo% "datos/L17-13.serie"
private theorem lG13f0 : lG13.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG13f1 : buscar baseL lG13.b lG13.mascara lG13.t.a lG13.d.a lG13.a := by decide +kernel
private theorem lG13f2 : buscar baseL lG13.b lG13.mascara lG13.t.b lG13.d.b lG13.l := by decide +kernel
private theorem lG13f3 : buscar baseL lG13.b lG13.mascara lG13.t.c lG13.d.c lG13.c := by decide +kernel
private theorem lG13f4 : enlaza baseL lG13.t lG13.d 1 lG13.u := by decide +kernel
private theorem lG13f5 : enlaza baseL lG13.t lG13.d 2 lG13.v := by decide +kernel
private theorem lG13f6 : enlaza baseL lG13.t lG13.d 3 lG13.w := by decide +kernel
private theorem lG13f7 : exporta baseL lG13.k lG13.t lG13.p := by decide +kernel
private theorem sellolG13 : Certifica baseL lG13 :=
  ⟨lG13f0,lG13f1,lG13f2,lG13f3,lG13f4,lG13f5,lG13f6,lG13f7⟩
private theorem lS13 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG13.k lG13.p := sellolG13.ampliar (z.en (by decide +kernel))

private noncomputable def lR13_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-13-0.lc"
private theorem lR13_0ok : lR13_0.todas (comprobarLocal columnas lG13.k lG13.p) := by decide +kernel
private theorem lR13_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR13_0) := locales (lS13 z) lR13_0ok

private noncomputable def lG14 : Grupo := tomaGrupo% "datos/L17-14.serie"
private theorem lG14f0 : lG14.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG14f1 : buscar baseL lG14.b lG14.mascara lG14.t.a lG14.d.a lG14.a := by decide +kernel
private theorem lG14f2 : buscar baseL lG14.b lG14.mascara lG14.t.b lG14.d.b lG14.l := by decide +kernel
private theorem lG14f3 : buscar baseL lG14.b lG14.mascara lG14.t.c lG14.d.c lG14.c := by decide +kernel
private theorem lG14f4 : enlaza baseL lG14.t lG14.d 1 lG14.u := by decide +kernel
private theorem lG14f5 : enlaza baseL lG14.t lG14.d 2 lG14.v := by decide +kernel
private theorem lG14f6 : enlaza baseL lG14.t lG14.d 3 lG14.w := by decide +kernel
private theorem lG14f7 : exporta baseL lG14.k lG14.t lG14.p := by decide +kernel
private theorem sellolG14 : Certifica baseL lG14 :=
  ⟨lG14f0,lG14f1,lG14f2,lG14f3,lG14f4,lG14f5,lG14f6,lG14f7⟩
private theorem lS14 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG14.k lG14.p := sellolG14.ampliar (z.en (by decide +kernel))

private noncomputable def lR14_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-14-0.lc"
private theorem lR14_0ok : lR14_0.todas (comprobarLocal columnas lG14.k lG14.p) := by decide +kernel
private theorem lR14_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR14_0) := locales (lS14 z) lR14_0ok

private noncomputable def lG15 : Grupo := tomaGrupo% "datos/L17-15.serie"
private theorem lG15f0 : lG15.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG15f1 : buscar baseL lG15.b lG15.mascara lG15.t.a lG15.d.a lG15.a := by decide +kernel
private theorem lG15f2 : buscar baseL lG15.b lG15.mascara lG15.t.b lG15.d.b lG15.l := by decide +kernel
private theorem lG15f3 : buscar baseL lG15.b lG15.mascara lG15.t.c lG15.d.c lG15.c := by decide +kernel
private theorem lG15f4 : enlaza baseL lG15.t lG15.d 1 lG15.u := by decide +kernel
private theorem lG15f5 : enlaza baseL lG15.t lG15.d 2 lG15.v := by decide +kernel
private theorem lG15f6 : enlaza baseL lG15.t lG15.d 3 lG15.w := by decide +kernel
private theorem lG15f7 : exporta baseL lG15.k lG15.t lG15.p := by decide +kernel
private theorem sellolG15 : Certifica baseL lG15 :=
  ⟨lG15f0,lG15f1,lG15f2,lG15f3,lG15f4,lG15f5,lG15f6,lG15f7⟩
private theorem lS15 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG15.k lG15.p := sellolG15.ampliar (z.en (by decide +kernel))

private noncomputable def lR15_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-15-0.lc"
private theorem lR15_0ok : lR15_0.todas (comprobarLocal columnas lG15.k lG15.p) := by decide +kernel
private theorem lR15_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR15_0) := locales (lS15 z) lR15_0ok

private noncomputable def lG16 : Grupo := tomaGrupo% "datos/L17-16.serie"
private theorem lG16f0 : lG16.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG16f1 : buscar baseL lG16.b lG16.mascara lG16.t.a lG16.d.a lG16.a := by decide +kernel
private theorem lG16f2 : buscar baseL lG16.b lG16.mascara lG16.t.b lG16.d.b lG16.l := by decide +kernel
private theorem lG16f3 : buscar baseL lG16.b lG16.mascara lG16.t.c lG16.d.c lG16.c := by decide +kernel
private theorem lG16f4 : enlaza baseL lG16.t lG16.d 1 lG16.u := by decide +kernel
private theorem lG16f5 : enlaza baseL lG16.t lG16.d 2 lG16.v := by decide +kernel
private theorem lG16f6 : enlaza baseL lG16.t lG16.d 3 lG16.w := by decide +kernel
private theorem lG16f7 : exporta baseL lG16.k lG16.t lG16.p := by decide +kernel
private theorem sellolG16 : Certifica baseL lG16 :=
  ⟨lG16f0,lG16f1,lG16f2,lG16f3,lG16f4,lG16f5,lG16f6,lG16f7⟩
private theorem lS16 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG16.k lG16.p := sellolG16.ampliar (z.en (by decide +kernel))

private noncomputable def lR16_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-16-0.lc"
private theorem lR16_0ok : lR16_0.todas (comprobarLocal columnas lG16.k lG16.p) := by decide +kernel
private theorem lR16_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR16_0) := locales (lS16 z) lR16_0ok

private noncomputable def lG17 : Grupo := tomaGrupo% "datos/L17-17.serie"
private theorem lG17f0 : lG17.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG17f1 : buscar baseL lG17.b lG17.mascara lG17.t.a lG17.d.a lG17.a := by decide +kernel
private theorem lG17f2 : buscar baseL lG17.b lG17.mascara lG17.t.b lG17.d.b lG17.l := by decide +kernel
private theorem lG17f3 : buscar baseL lG17.b lG17.mascara lG17.t.c lG17.d.c lG17.c := by decide +kernel
private theorem lG17f4 : enlaza baseL lG17.t lG17.d 1 lG17.u := by decide +kernel
private theorem lG17f5 : enlaza baseL lG17.t lG17.d 2 lG17.v := by decide +kernel
private theorem lG17f6 : enlaza baseL lG17.t lG17.d 3 lG17.w := by decide +kernel
private theorem lG17f7 : exporta baseL lG17.k lG17.t lG17.p := by decide +kernel
private theorem sellolG17 : Certifica baseL lG17 :=
  ⟨lG17f0,lG17f1,lG17f2,lG17f3,lG17f4,lG17f5,lG17f6,lG17f7⟩
private theorem lS17 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG17.k lG17.p := sellolG17.ampliar (z.en (by decide +kernel))

private noncomputable def lR17_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-17-0.lc"
private theorem lR17_0ok : lR17_0.todas (comprobarLocal columnas lG17.k lG17.p) := by decide +kernel
private theorem lR17_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR17_0) := locales (lS17 z) lR17_0ok

private noncomputable def lG18 : Grupo := tomaGrupo% "datos/L17-18.serie"
private theorem lG18f0 : lG18.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG18f1 : buscar baseL lG18.b lG18.mascara lG18.t.a lG18.d.a lG18.a := by decide +kernel
private theorem lG18f2 : buscar baseL lG18.b lG18.mascara lG18.t.b lG18.d.b lG18.l := by decide +kernel
private theorem lG18f3 : buscar baseL lG18.b lG18.mascara lG18.t.c lG18.d.c lG18.c := by decide +kernel
private theorem lG18f4 : enlaza baseL lG18.t lG18.d 1 lG18.u := by decide +kernel
private theorem lG18f5 : enlaza baseL lG18.t lG18.d 2 lG18.v := by decide +kernel
private theorem lG18f6 : enlaza baseL lG18.t lG18.d 3 lG18.w := by decide +kernel
private theorem lG18f7 : exporta baseL lG18.k lG18.t lG18.p := by decide +kernel
private theorem sellolG18 : Certifica baseL lG18 :=
  ⟨lG18f0,lG18f1,lG18f2,lG18f3,lG18f4,lG18f5,lG18f6,lG18f7⟩
private theorem lS18 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG18.k lG18.p := sellolG18.ampliar (z.en (by decide +kernel))

private noncomputable def lR18_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-18-0.lc"
private theorem lR18_0ok : lR18_0.todas (comprobarLocal columnas lG18.k lG18.p) := by decide +kernel
private theorem lR18_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR18_0) := locales (lS18 z) lR18_0ok

private noncomputable def lG19 : Grupo := tomaGrupo% "datos/L17-19.serie"
private theorem lG19f0 : lG19.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG19f1 : buscar baseL lG19.b lG19.mascara lG19.t.a lG19.d.a lG19.a := by decide +kernel
private theorem lG19f2 : buscar baseL lG19.b lG19.mascara lG19.t.b lG19.d.b lG19.l := by decide +kernel
private theorem lG19f3 : buscar baseL lG19.b lG19.mascara lG19.t.c lG19.d.c lG19.c := by decide +kernel
private theorem lG19f4 : enlaza baseL lG19.t lG19.d 1 lG19.u := by decide +kernel
private theorem lG19f5 : enlaza baseL lG19.t lG19.d 2 lG19.v := by decide +kernel
private theorem lG19f6 : enlaza baseL lG19.t lG19.d 3 lG19.w := by decide +kernel
private theorem lG19f7 : exporta baseL lG19.k lG19.t lG19.p := by decide +kernel
private theorem sellolG19 : Certifica baseL lG19 :=
  ⟨lG19f0,lG19f1,lG19f2,lG19f3,lG19f4,lG19f5,lG19f6,lG19f7⟩
private theorem lS19 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG19.k lG19.p := sellolG19.ampliar (z.en (by decide +kernel))

private noncomputable def lR19_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-19-0.lc"
private theorem lR19_0ok : lR19_0.todas (comprobarLocal columnas lG19.k lG19.p) := by decide +kernel
private theorem lR19_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR19_0) := locales (lS19 z) lR19_0ok

private noncomputable def lG20 : Grupo := tomaGrupo% "datos/L17-20.serie"
private theorem lG20f0 : lG20.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG20f1 : buscar baseL lG20.b lG20.mascara lG20.t.a lG20.d.a lG20.a := by decide +kernel
private theorem lG20f2 : buscar baseL lG20.b lG20.mascara lG20.t.b lG20.d.b lG20.l := by decide +kernel
private theorem lG20f3 : buscar baseL lG20.b lG20.mascara lG20.t.c lG20.d.c lG20.c := by decide +kernel
private theorem lG20f4 : enlaza baseL lG20.t lG20.d 1 lG20.u := by decide +kernel
private theorem lG20f5 : enlaza baseL lG20.t lG20.d 2 lG20.v := by decide +kernel
private theorem lG20f6 : enlaza baseL lG20.t lG20.d 3 lG20.w := by decide +kernel
private theorem lG20f7 : exporta baseL lG20.k lG20.t lG20.p := by decide +kernel
private theorem sellolG20 : Certifica baseL lG20 :=
  ⟨lG20f0,lG20f1,lG20f2,lG20f3,lG20f4,lG20f5,lG20f6,lG20f7⟩
private theorem lS20 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG20.k lG20.p := sellolG20.ampliar (z.en (by decide +kernel))

private noncomputable def lR20_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-20-0.lc"
private theorem lR20_0ok : lR20_0.todas (comprobarLocal columnas lG20.k lG20.p) := by decide +kernel
private theorem lR20_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR20_0) := locales (lS20 z) lR20_0ok

private noncomputable def lG21 : Grupo := tomaGrupo% "datos/L17-21.serie"
private theorem lG21f0 : lG21.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG21f1 : buscar baseL lG21.b lG21.mascara lG21.t.a lG21.d.a lG21.a := by decide +kernel
private theorem lG21f2 : buscar baseL lG21.b lG21.mascara lG21.t.b lG21.d.b lG21.l := by decide +kernel
private theorem lG21f3 : buscar baseL lG21.b lG21.mascara lG21.t.c lG21.d.c lG21.c := by decide +kernel
private theorem lG21f4 : enlaza baseL lG21.t lG21.d 1 lG21.u := by decide +kernel
private theorem lG21f5 : enlaza baseL lG21.t lG21.d 2 lG21.v := by decide +kernel
private theorem lG21f6 : enlaza baseL lG21.t lG21.d 3 lG21.w := by decide +kernel
private theorem lG21f7 : exporta baseL lG21.k lG21.t lG21.p := by decide +kernel
private theorem sellolG21 : Certifica baseL lG21 :=
  ⟨lG21f0,lG21f1,lG21f2,lG21f3,lG21f4,lG21f5,lG21f6,lG21f7⟩
private theorem lS21 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG21.k lG21.p := sellolG21.ampliar (z.en (by decide +kernel))

private noncomputable def lR21_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-21-0.lc"
private theorem lR21_0ok : lR21_0.todas (comprobarLocal columnas lG21.k lG21.p) := by decide +kernel
private theorem lR21_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR21_0) := locales (lS21 z) lR21_0ok

private noncomputable def lG22 : Grupo := tomaGrupo% "datos/L17-22.serie"
private theorem lG22f0 : lG22.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG22f1 : buscar baseL lG22.b lG22.mascara lG22.t.a lG22.d.a lG22.a := by decide +kernel
private theorem lG22f2 : buscar baseL lG22.b lG22.mascara lG22.t.b lG22.d.b lG22.l := by decide +kernel
private theorem lG22f3 : buscar baseL lG22.b lG22.mascara lG22.t.c lG22.d.c lG22.c := by decide +kernel
private theorem lG22f4 : enlaza baseL lG22.t lG22.d 1 lG22.u := by decide +kernel
private theorem lG22f5 : enlaza baseL lG22.t lG22.d 2 lG22.v := by decide +kernel
private theorem lG22f6 : enlaza baseL lG22.t lG22.d 3 lG22.w := by decide +kernel
private theorem lG22f7 : exporta baseL lG22.k lG22.t lG22.p := by decide +kernel
private theorem sellolG22 : Certifica baseL lG22 :=
  ⟨lG22f0,lG22f1,lG22f2,lG22f3,lG22f4,lG22f5,lG22f6,lG22f7⟩
private theorem lS22 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG22.k lG22.p := sellolG22.ampliar (z.en (by decide +kernel))

private noncomputable def lR22_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-22-0.lc"
private theorem lR22_0ok : lR22_0.todas (comprobarLocal columnas lG22.k lG22.p) := by decide +kernel
private theorem lR22_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR22_0) := locales (lS22 z) lR22_0ok

private noncomputable def lG23 : Grupo := tomaGrupo% "datos/L17-23.serie"
private theorem lG23f0 : lG23.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG23f1 : buscar baseL lG23.b lG23.mascara lG23.t.a lG23.d.a lG23.a := by decide +kernel
private theorem lG23f2 : buscar baseL lG23.b lG23.mascara lG23.t.b lG23.d.b lG23.l := by decide +kernel
private theorem lG23f3 : buscar baseL lG23.b lG23.mascara lG23.t.c lG23.d.c lG23.c := by decide +kernel
private theorem lG23f4 : enlaza baseL lG23.t lG23.d 1 lG23.u := by decide +kernel
private theorem lG23f5 : enlaza baseL lG23.t lG23.d 2 lG23.v := by decide +kernel
private theorem lG23f6 : enlaza baseL lG23.t lG23.d 3 lG23.w := by decide +kernel
private theorem lG23f7 : exporta baseL lG23.k lG23.t lG23.p := by decide +kernel
private theorem sellolG23 : Certifica baseL lG23 :=
  ⟨lG23f0,lG23f1,lG23f2,lG23f3,lG23f4,lG23f5,lG23f6,lG23f7⟩
private theorem lS23 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG23.k lG23.p := sellolG23.ampliar (z.en (by decide +kernel))

private noncomputable def lR23_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-23-0.lc"
private theorem lR23_0ok : lR23_0.todas (comprobarLocal columnas lG23.k lG23.p) := by decide +kernel
private theorem lR23_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR23_0) := locales (lS23 z) lR23_0ok

private noncomputable def lG24 : Grupo := tomaGrupo% "datos/L17-24.serie"
private theorem lG24f0 : lG24.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG24f1 : buscar baseL lG24.b lG24.mascara lG24.t.a lG24.d.a lG24.a := by decide +kernel
private theorem lG24f2 : buscar baseL lG24.b lG24.mascara lG24.t.b lG24.d.b lG24.l := by decide +kernel
private theorem lG24f3 : buscar baseL lG24.b lG24.mascara lG24.t.c lG24.d.c lG24.c := by decide +kernel
private theorem lG24f4 : enlaza baseL lG24.t lG24.d 1 lG24.u := by decide +kernel
private theorem lG24f5 : enlaza baseL lG24.t lG24.d 2 lG24.v := by decide +kernel
private theorem lG24f6 : enlaza baseL lG24.t lG24.d 3 lG24.w := by decide +kernel
private theorem lG24f7 : exporta baseL lG24.k lG24.t lG24.p := by decide +kernel
private theorem sellolG24 : Certifica baseL lG24 :=
  ⟨lG24f0,lG24f1,lG24f2,lG24f3,lG24f4,lG24f5,lG24f6,lG24f7⟩
private theorem lS24 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG24.k lG24.p := sellolG24.ampliar (z.en (by decide +kernel))

private noncomputable def lR24_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-24-0.lc"
private theorem lR24_0ok : lR24_0.todas (comprobarLocal columnas lG24.k lG24.p) := by decide +kernel
private theorem lR24_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR24_0) := locales (lS24 z) lR24_0ok

private noncomputable def lG25 : Grupo := tomaGrupo% "datos/L17-25.serie"
private theorem lG25f0 : lG25.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG25f1 : buscar baseL lG25.b lG25.mascara lG25.t.a lG25.d.a lG25.a := by decide +kernel
private theorem lG25f2 : buscar baseL lG25.b lG25.mascara lG25.t.b lG25.d.b lG25.l := by decide +kernel
private theorem lG25f3 : buscar baseL lG25.b lG25.mascara lG25.t.c lG25.d.c lG25.c := by decide +kernel
private theorem lG25f4 : enlaza baseL lG25.t lG25.d 1 lG25.u := by decide +kernel
private theorem lG25f5 : enlaza baseL lG25.t lG25.d 2 lG25.v := by decide +kernel
private theorem lG25f6 : enlaza baseL lG25.t lG25.d 3 lG25.w := by decide +kernel
private theorem lG25f7 : exporta baseL lG25.k lG25.t lG25.p := by decide +kernel
private theorem sellolG25 : Certifica baseL lG25 :=
  ⟨lG25f0,lG25f1,lG25f2,lG25f3,lG25f4,lG25f5,lG25f6,lG25f7⟩
private theorem lS25 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG25.k lG25.p := sellolG25.ampliar (z.en (by decide +kernel))

private noncomputable def lR25_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-25-0.lc"
private theorem lR25_0ok : lR25_0.todas (comprobarLocal columnas lG25.k lG25.p) := by decide +kernel
private theorem lR25_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR25_0) := locales (lS25 z) lR25_0ok

private noncomputable def lG26 : Grupo := tomaGrupo% "datos/L17-26.serie"
private theorem lG26f0 : lG26.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG26f1 : buscar baseL lG26.b lG26.mascara lG26.t.a lG26.d.a lG26.a := by decide +kernel
private theorem lG26f2 : buscar baseL lG26.b lG26.mascara lG26.t.b lG26.d.b lG26.l := by decide +kernel
private theorem lG26f3 : buscar baseL lG26.b lG26.mascara lG26.t.c lG26.d.c lG26.c := by decide +kernel
private theorem lG26f4 : enlaza baseL lG26.t lG26.d 1 lG26.u := by decide +kernel
private theorem lG26f5 : enlaza baseL lG26.t lG26.d 2 lG26.v := by decide +kernel
private theorem lG26f6 : enlaza baseL lG26.t lG26.d 3 lG26.w := by decide +kernel
private theorem lG26f7 : exporta baseL lG26.k lG26.t lG26.p := by decide +kernel
private theorem sellolG26 : Certifica baseL lG26 :=
  ⟨lG26f0,lG26f1,lG26f2,lG26f3,lG26f4,lG26f5,lG26f6,lG26f7⟩
private theorem lS26 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG26.k lG26.p := sellolG26.ampliar (z.en (by decide +kernel))

private noncomputable def lR26_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-26-0.lc"
private theorem lR26_0ok : lR26_0.todas (comprobarLocal columnas lG26.k lG26.p) := by decide +kernel
private theorem lR26_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR26_0) := locales (lS26 z) lR26_0ok

private noncomputable def lG27 : Grupo := tomaGrupo% "datos/L17-27.serie"
private theorem lG27f0 : lG27.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG27f1 : buscar baseL lG27.b lG27.mascara lG27.t.a lG27.d.a lG27.a := by decide +kernel
private theorem lG27f2 : buscar baseL lG27.b lG27.mascara lG27.t.b lG27.d.b lG27.l := by decide +kernel
private theorem lG27f3 : buscar baseL lG27.b lG27.mascara lG27.t.c lG27.d.c lG27.c := by decide +kernel
private theorem lG27f4 : enlaza baseL lG27.t lG27.d 1 lG27.u := by decide +kernel
private theorem lG27f5 : enlaza baseL lG27.t lG27.d 2 lG27.v := by decide +kernel
private theorem lG27f6 : enlaza baseL lG27.t lG27.d 3 lG27.w := by decide +kernel
private theorem lG27f7 : exporta baseL lG27.k lG27.t lG27.p := by decide +kernel
private theorem sellolG27 : Certifica baseL lG27 :=
  ⟨lG27f0,lG27f1,lG27f2,lG27f3,lG27f4,lG27f5,lG27f6,lG27f7⟩
private theorem lS27 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG27.k lG27.p := sellolG27.ampliar (z.en (by decide +kernel))

private noncomputable def lR27_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-27-0.lc"
private theorem lR27_0ok : lR27_0.todas (comprobarLocal columnas lG27.k lG27.p) := by decide +kernel
private theorem lR27_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR27_0) := locales (lS27 z) lR27_0ok

private noncomputable def lG28 : Grupo := tomaGrupo% "datos/L17-28.serie"
private theorem lG28f0 : lG28.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG28f1 : buscar baseL lG28.b lG28.mascara lG28.t.a lG28.d.a lG28.a := by decide +kernel
private theorem lG28f2 : buscar baseL lG28.b lG28.mascara lG28.t.b lG28.d.b lG28.l := by decide +kernel
private theorem lG28f3 : buscar baseL lG28.b lG28.mascara lG28.t.c lG28.d.c lG28.c := by decide +kernel
private theorem lG28f4 : enlaza baseL lG28.t lG28.d 1 lG28.u := by decide +kernel
private theorem lG28f5 : enlaza baseL lG28.t lG28.d 2 lG28.v := by decide +kernel
private theorem lG28f6 : enlaza baseL lG28.t lG28.d 3 lG28.w := by decide +kernel
private theorem lG28f7 : exporta baseL lG28.k lG28.t lG28.p := by decide +kernel
private theorem sellolG28 : Certifica baseL lG28 :=
  ⟨lG28f0,lG28f1,lG28f2,lG28f3,lG28f4,lG28f5,lG28f6,lG28f7⟩
private theorem lS28 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG28.k lG28.p := sellolG28.ampliar (z.en (by decide +kernel))

private noncomputable def lR28_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-28-0.lc"
private theorem lR28_0ok : lR28_0.todas (comprobarLocal columnas lG28.k lG28.p) := by decide +kernel
private theorem lR28_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR28_0) := locales (lS28 z) lR28_0ok

private noncomputable def lG29 : Grupo := tomaGrupo% "datos/L17-29.serie"
private theorem lG29f0 : lG29.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG29f1 : buscar baseL lG29.b lG29.mascara lG29.t.a lG29.d.a lG29.a := by decide +kernel
private theorem lG29f2 : buscar baseL lG29.b lG29.mascara lG29.t.b lG29.d.b lG29.l := by decide +kernel
private theorem lG29f3 : buscar baseL lG29.b lG29.mascara lG29.t.c lG29.d.c lG29.c := by decide +kernel
private theorem lG29f4 : enlaza baseL lG29.t lG29.d 1 lG29.u := by decide +kernel
private theorem lG29f5 : enlaza baseL lG29.t lG29.d 2 lG29.v := by decide +kernel
private theorem lG29f6 : enlaza baseL lG29.t lG29.d 3 lG29.w := by decide +kernel
private theorem lG29f7 : exporta baseL lG29.k lG29.t lG29.p := by decide +kernel
private theorem sellolG29 : Certifica baseL lG29 :=
  ⟨lG29f0,lG29f1,lG29f2,lG29f3,lG29f4,lG29f5,lG29f6,lG29f7⟩
private theorem lS29 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG29.k lG29.p := sellolG29.ampliar (z.en (by decide +kernel))

private noncomputable def lR29_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-29-0.lc"
private theorem lR29_0ok : lR29_0.todas (comprobarLocal columnas lG29.k lG29.p) := by decide +kernel
private theorem lR29_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR29_0) := locales (lS29 z) lR29_0ok

private noncomputable def lG30 : Grupo := tomaGrupo% "datos/L17-30.serie"
private theorem lG30f0 : lG30.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG30f1 : buscar baseL lG30.b lG30.mascara lG30.t.a lG30.d.a lG30.a := by decide +kernel
private theorem lG30f2 : buscar baseL lG30.b lG30.mascara lG30.t.b lG30.d.b lG30.l := by decide +kernel
private theorem lG30f3 : buscar baseL lG30.b lG30.mascara lG30.t.c lG30.d.c lG30.c := by decide +kernel
private theorem lG30f4 : enlaza baseL lG30.t lG30.d 1 lG30.u := by decide +kernel
private theorem lG30f5 : enlaza baseL lG30.t lG30.d 2 lG30.v := by decide +kernel
private theorem lG30f6 : enlaza baseL lG30.t lG30.d 3 lG30.w := by decide +kernel
private theorem lG30f7 : exporta baseL lG30.k lG30.t lG30.p := by decide +kernel
private theorem sellolG30 : Certifica baseL lG30 :=
  ⟨lG30f0,lG30f1,lG30f2,lG30f3,lG30f4,lG30f5,lG30f6,lG30f7⟩
private theorem lS30 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG30.k lG30.p := sellolG30.ampliar (z.en (by decide +kernel))

private noncomputable def lR30_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-30-0.lc"
private theorem lR30_0ok : lR30_0.todas (comprobarLocal columnas lG30.k lG30.p) := by decide +kernel
private theorem lR30_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR30_0) := locales (lS30 z) lR30_0ok

private noncomputable def lG31 : Grupo := tomaGrupo% "datos/L17-31.serie"
private theorem lG31f0 : lG31.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG31f1 : buscar baseL lG31.b lG31.mascara lG31.t.a lG31.d.a lG31.a := by decide +kernel
private theorem lG31f2 : buscar baseL lG31.b lG31.mascara lG31.t.b lG31.d.b lG31.l := by decide +kernel
private theorem lG31f3 : buscar baseL lG31.b lG31.mascara lG31.t.c lG31.d.c lG31.c := by decide +kernel
private theorem lG31f4 : enlaza baseL lG31.t lG31.d 1 lG31.u := by decide +kernel
private theorem lG31f5 : enlaza baseL lG31.t lG31.d 2 lG31.v := by decide +kernel
private theorem lG31f6 : enlaza baseL lG31.t lG31.d 3 lG31.w := by decide +kernel
private theorem lG31f7 : exporta baseL lG31.k lG31.t lG31.p := by decide +kernel
private theorem sellolG31 : Certifica baseL lG31 :=
  ⟨lG31f0,lG31f1,lG31f2,lG31f3,lG31f4,lG31f5,lG31f6,lG31f7⟩
private theorem lS31 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG31.k lG31.p := sellolG31.ampliar (z.en (by decide +kernel))

private noncomputable def lR31_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-31-0.lc"
private theorem lR31_0ok : lR31_0.todas (comprobarLocal columnas lG31.k lG31.p) := by decide +kernel
private theorem lR31_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR31_0) := locales (lS31 z) lR31_0ok

private noncomputable def lG32 : Grupo := tomaGrupo% "datos/L17-32.serie"
private theorem lG32f0 : lG32.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG32f1 : buscar baseL lG32.b lG32.mascara lG32.t.a lG32.d.a lG32.a := by decide +kernel
private theorem lG32f2 : buscar baseL lG32.b lG32.mascara lG32.t.b lG32.d.b lG32.l := by decide +kernel
private theorem lG32f3 : buscar baseL lG32.b lG32.mascara lG32.t.c lG32.d.c lG32.c := by decide +kernel
private theorem lG32f4 : enlaza baseL lG32.t lG32.d 1 lG32.u := by decide +kernel
private theorem lG32f5 : enlaza baseL lG32.t lG32.d 2 lG32.v := by decide +kernel
private theorem lG32f6 : enlaza baseL lG32.t lG32.d 3 lG32.w := by decide +kernel
private theorem lG32f7 : exporta baseL lG32.k lG32.t lG32.p := by decide +kernel
private theorem sellolG32 : Certifica baseL lG32 :=
  ⟨lG32f0,lG32f1,lG32f2,lG32f3,lG32f4,lG32f5,lG32f6,lG32f7⟩
private theorem lS32 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG32.k lG32.p := sellolG32.ampliar (z.en (by decide +kernel))

private noncomputable def lR32_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-32-0.lc"
private theorem lR32_0ok : lR32_0.todas (comprobarLocal columnas lG32.k lG32.p) := by decide +kernel
private theorem lR32_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR32_0) := locales (lS32 z) lR32_0ok

private noncomputable def lG33 : Grupo := tomaGrupo% "datos/L17-33.serie"
private theorem lG33f0 : lG33.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG33f1 : buscar baseL lG33.b lG33.mascara lG33.t.a lG33.d.a lG33.a := by decide +kernel
private theorem lG33f2 : buscar baseL lG33.b lG33.mascara lG33.t.b lG33.d.b lG33.l := by decide +kernel
private theorem lG33f3 : buscar baseL lG33.b lG33.mascara lG33.t.c lG33.d.c lG33.c := by decide +kernel
private theorem lG33f4 : enlaza baseL lG33.t lG33.d 1 lG33.u := by decide +kernel
private theorem lG33f5 : enlaza baseL lG33.t lG33.d 2 lG33.v := by decide +kernel
private theorem lG33f6 : enlaza baseL lG33.t lG33.d 3 lG33.w := by decide +kernel
private theorem lG33f7 : exporta baseL lG33.k lG33.t lG33.p := by decide +kernel
private theorem sellolG33 : Certifica baseL lG33 :=
  ⟨lG33f0,lG33f1,lG33f2,lG33f3,lG33f4,lG33f5,lG33f6,lG33f7⟩
private theorem lS33 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG33.k lG33.p := sellolG33.ampliar (z.en (by decide +kernel))

private noncomputable def lR33_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-33-0.lc"
private theorem lR33_0ok : lR33_0.todas (comprobarLocal columnas lG33.k lG33.p) := by decide +kernel
private theorem lR33_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR33_0) := locales (lS33 z) lR33_0ok

private noncomputable def lG34 : Grupo := tomaGrupo% "datos/L17-34.serie"
private theorem lG34f0 : lG34.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG34f1 : buscar baseL lG34.b lG34.mascara lG34.t.a lG34.d.a lG34.a := by decide +kernel
private theorem lG34f2 : buscar baseL lG34.b lG34.mascara lG34.t.b lG34.d.b lG34.l := by decide +kernel
private theorem lG34f3 : buscar baseL lG34.b lG34.mascara lG34.t.c lG34.d.c lG34.c := by decide +kernel
private theorem lG34f4 : enlaza baseL lG34.t lG34.d 1 lG34.u := by decide +kernel
private theorem lG34f5 : enlaza baseL lG34.t lG34.d 2 lG34.v := by decide +kernel
private theorem lG34f6 : enlaza baseL lG34.t lG34.d 3 lG34.w := by decide +kernel
private theorem lG34f7 : exporta baseL lG34.k lG34.t lG34.p := by decide +kernel
private theorem sellolG34 : Certifica baseL lG34 :=
  ⟨lG34f0,lG34f1,lG34f2,lG34f3,lG34f4,lG34f5,lG34f6,lG34f7⟩
private theorem lS34 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG34.k lG34.p := sellolG34.ampliar (z.en (by decide +kernel))

private noncomputable def lR34_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-34-0.lc"
private theorem lR34_0ok : lR34_0.todas (comprobarLocal columnas lG34.k lG34.p) := by decide +kernel
private theorem lR34_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR34_0) := locales (lS34 z) lR34_0ok

private noncomputable def lG35 : Grupo := tomaGrupo% "datos/L17-35.serie"
private theorem lG35f0 : lG35.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG35f1 : buscar baseL lG35.b lG35.mascara lG35.t.a lG35.d.a lG35.a := by decide +kernel
private theorem lG35f2 : buscar baseL lG35.b lG35.mascara lG35.t.b lG35.d.b lG35.l := by decide +kernel
private theorem lG35f3 : buscar baseL lG35.b lG35.mascara lG35.t.c lG35.d.c lG35.c := by decide +kernel
private theorem lG35f4 : enlaza baseL lG35.t lG35.d 1 lG35.u := by decide +kernel
private theorem lG35f5 : enlaza baseL lG35.t lG35.d 2 lG35.v := by decide +kernel
private theorem lG35f6 : enlaza baseL lG35.t lG35.d 3 lG35.w := by decide +kernel
private theorem lG35f7 : exporta baseL lG35.k lG35.t lG35.p := by decide +kernel
private theorem sellolG35 : Certifica baseL lG35 :=
  ⟨lG35f0,lG35f1,lG35f2,lG35f3,lG35f4,lG35f5,lG35f6,lG35f7⟩
private theorem lS35 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG35.k lG35.p := sellolG35.ampliar (z.en (by decide +kernel))

private noncomputable def lR35_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-35-0.lc"
private theorem lR35_0ok : lR35_0.todas (comprobarLocal columnas lG35.k lG35.p) := by decide +kernel
private theorem lR35_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR35_0) := locales (lS35 z) lR35_0ok

private noncomputable def lG36 : Grupo := tomaGrupo% "datos/L17-36.serie"
private theorem lG36f0 : lG36.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG36f1 : buscar baseL lG36.b lG36.mascara lG36.t.a lG36.d.a lG36.a := by decide +kernel
private theorem lG36f2 : buscar baseL lG36.b lG36.mascara lG36.t.b lG36.d.b lG36.l := by decide +kernel
private theorem lG36f3 : buscar baseL lG36.b lG36.mascara lG36.t.c lG36.d.c lG36.c := by decide +kernel
private theorem lG36f4 : enlaza baseL lG36.t lG36.d 1 lG36.u := by decide +kernel
private theorem lG36f5 : enlaza baseL lG36.t lG36.d 2 lG36.v := by decide +kernel
private theorem lG36f6 : enlaza baseL lG36.t lG36.d 3 lG36.w := by decide +kernel
private theorem lG36f7 : exporta baseL lG36.k lG36.t lG36.p := by decide +kernel
private theorem sellolG36 : Certifica baseL lG36 :=
  ⟨lG36f0,lG36f1,lG36f2,lG36f3,lG36f4,lG36f5,lG36f6,lG36f7⟩
private theorem lS36 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG36.k lG36.p := sellolG36.ampliar (z.en (by decide +kernel))

private noncomputable def lR36_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-36-0.lc"
private theorem lR36_0ok : lR36_0.todas (comprobarLocal columnas lG36.k lG36.p) := by decide +kernel
private theorem lR36_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR36_0) := locales (lS36 z) lR36_0ok

private noncomputable def lG37 : Grupo := tomaGrupo% "datos/L17-37.serie"
private theorem lG37f0 : lG37.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG37f1 : buscar baseL lG37.b lG37.mascara lG37.t.a lG37.d.a lG37.a := by decide +kernel
private theorem lG37f2 : buscar baseL lG37.b lG37.mascara lG37.t.b lG37.d.b lG37.l := by decide +kernel
private theorem lG37f3 : buscar baseL lG37.b lG37.mascara lG37.t.c lG37.d.c lG37.c := by decide +kernel
private theorem lG37f4 : enlaza baseL lG37.t lG37.d 1 lG37.u := by decide +kernel
private theorem lG37f5 : enlaza baseL lG37.t lG37.d 2 lG37.v := by decide +kernel
private theorem lG37f6 : enlaza baseL lG37.t lG37.d 3 lG37.w := by decide +kernel
private theorem lG37f7 : exporta baseL lG37.k lG37.t lG37.p := by decide +kernel
private theorem sellolG37 : Certifica baseL lG37 :=
  ⟨lG37f0,lG37f1,lG37f2,lG37f3,lG37f4,lG37f5,lG37f6,lG37f7⟩
private theorem lS37 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG37.k lG37.p := sellolG37.ampliar (z.en (by decide +kernel))

private noncomputable def lR37_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-37-0.lc"
private theorem lR37_0ok : lR37_0.todas (comprobarLocal columnas lG37.k lG37.p) := by decide +kernel
private theorem lR37_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR37_0) := locales (lS37 z) lR37_0ok

private noncomputable def lG38 : Grupo := tomaGrupo% "datos/L17-38.serie"
private theorem lG38f0 : lG38.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG38f1 : buscar baseL lG38.b lG38.mascara lG38.t.a lG38.d.a lG38.a := by decide +kernel
private theorem lG38f2 : buscar baseL lG38.b lG38.mascara lG38.t.b lG38.d.b lG38.l := by decide +kernel
private theorem lG38f3 : buscar baseL lG38.b lG38.mascara lG38.t.c lG38.d.c lG38.c := by decide +kernel
private theorem lG38f4 : enlaza baseL lG38.t lG38.d 1 lG38.u := by decide +kernel
private theorem lG38f5 : enlaza baseL lG38.t lG38.d 2 lG38.v := by decide +kernel
private theorem lG38f6 : enlaza baseL lG38.t lG38.d 3 lG38.w := by decide +kernel
private theorem lG38f7 : exporta baseL lG38.k lG38.t lG38.p := by decide +kernel
private theorem sellolG38 : Certifica baseL lG38 :=
  ⟨lG38f0,lG38f1,lG38f2,lG38f3,lG38f4,lG38f5,lG38f6,lG38f7⟩
private theorem lS38 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG38.k lG38.p := sellolG38.ampliar (z.en (by decide +kernel))

private noncomputable def lR38_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-38-0.lc"
private theorem lR38_0ok : lR38_0.todas (comprobarLocal columnas lG38.k lG38.p) := by decide +kernel
private theorem lR38_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR38_0) := locales (lS38 z) lR38_0ok

private noncomputable def lG39 : Grupo := tomaGrupo% "datos/L17-39.serie"
private theorem lG39f0 : lG39.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG39f1 : buscar baseL lG39.b lG39.mascara lG39.t.a lG39.d.a lG39.a := by decide +kernel
private theorem lG39f2 : buscar baseL lG39.b lG39.mascara lG39.t.b lG39.d.b lG39.l := by decide +kernel
private theorem lG39f3 : buscar baseL lG39.b lG39.mascara lG39.t.c lG39.d.c lG39.c := by decide +kernel
private theorem lG39f4 : enlaza baseL lG39.t lG39.d 1 lG39.u := by decide +kernel
private theorem lG39f5 : enlaza baseL lG39.t lG39.d 2 lG39.v := by decide +kernel
private theorem lG39f6 : enlaza baseL lG39.t lG39.d 3 lG39.w := by decide +kernel
private theorem lG39f7 : exporta baseL lG39.k lG39.t lG39.p := by decide +kernel
private theorem sellolG39 : Certifica baseL lG39 :=
  ⟨lG39f0,lG39f1,lG39f2,lG39f3,lG39f4,lG39f5,lG39f6,lG39f7⟩
private theorem lS39 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG39.k lG39.p := sellolG39.ampliar (z.en (by decide +kernel))

private noncomputable def lR39_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-39-0.lc"
private theorem lR39_0ok : lR39_0.todas (comprobarLocal columnas lG39.k lG39.p) := by decide +kernel
private theorem lR39_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR39_0) := locales (lS39 z) lR39_0ok

private noncomputable def lG40 : Grupo := tomaGrupo% "datos/L17-40.serie"
private theorem lG40f0 : lG40.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG40f1 : buscar baseL lG40.b lG40.mascara lG40.t.a lG40.d.a lG40.a := by decide +kernel
private theorem lG40f2 : buscar baseL lG40.b lG40.mascara lG40.t.b lG40.d.b lG40.l := by decide +kernel
private theorem lG40f3 : buscar baseL lG40.b lG40.mascara lG40.t.c lG40.d.c lG40.c := by decide +kernel
private theorem lG40f4 : enlaza baseL lG40.t lG40.d 1 lG40.u := by decide +kernel
private theorem lG40f5 : enlaza baseL lG40.t lG40.d 2 lG40.v := by decide +kernel
private theorem lG40f6 : enlaza baseL lG40.t lG40.d 3 lG40.w := by decide +kernel
private theorem lG40f7 : exporta baseL lG40.k lG40.t lG40.p := by decide +kernel
private theorem sellolG40 : Certifica baseL lG40 :=
  ⟨lG40f0,lG40f1,lG40f2,lG40f3,lG40f4,lG40f5,lG40f6,lG40f7⟩
private theorem lS40 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG40.k lG40.p := sellolG40.ampliar (z.en (by decide +kernel))

private noncomputable def lR40_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-40-0.lc"
private theorem lR40_0ok : lR40_0.todas (comprobarLocal columnas lG40.k lG40.p) := by decide +kernel
private theorem lR40_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR40_0) := locales (lS40 z) lR40_0ok

private noncomputable def lG41 : Grupo := tomaGrupo% "datos/L17-41.serie"
private theorem lG41f0 : lG41.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG41f1 : buscar baseL lG41.b lG41.mascara lG41.t.a lG41.d.a lG41.a := by decide +kernel
private theorem lG41f2 : buscar baseL lG41.b lG41.mascara lG41.t.b lG41.d.b lG41.l := by decide +kernel
private theorem lG41f3 : buscar baseL lG41.b lG41.mascara lG41.t.c lG41.d.c lG41.c := by decide +kernel
private theorem lG41f4 : enlaza baseL lG41.t lG41.d 1 lG41.u := by decide +kernel
private theorem lG41f5 : enlaza baseL lG41.t lG41.d 2 lG41.v := by decide +kernel
private theorem lG41f6 : enlaza baseL lG41.t lG41.d 3 lG41.w := by decide +kernel
private theorem lG41f7 : exporta baseL lG41.k lG41.t lG41.p := by decide +kernel
private theorem sellolG41 : Certifica baseL lG41 :=
  ⟨lG41f0,lG41f1,lG41f2,lG41f3,lG41f4,lG41f5,lG41f6,lG41f7⟩
private theorem lS41 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG41.k lG41.p := sellolG41.ampliar (z.en (by decide +kernel))

private noncomputable def lR41_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-41-0.lc"
private theorem lR41_0ok : lR41_0.todas (comprobarLocal columnas lG41.k lG41.p) := by decide +kernel
private theorem lR41_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR41_0) := locales (lS41 z) lR41_0ok

private noncomputable def lG42 : Grupo := tomaGrupo% "datos/L17-42.serie"
private theorem lG42f0 : lG42.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG42f1 : buscar baseL lG42.b lG42.mascara lG42.t.a lG42.d.a lG42.a := by decide +kernel
private theorem lG42f2 : buscar baseL lG42.b lG42.mascara lG42.t.b lG42.d.b lG42.l := by decide +kernel
private theorem lG42f3 : buscar baseL lG42.b lG42.mascara lG42.t.c lG42.d.c lG42.c := by decide +kernel
private theorem lG42f4 : enlaza baseL lG42.t lG42.d 1 lG42.u := by decide +kernel
private theorem lG42f5 : enlaza baseL lG42.t lG42.d 2 lG42.v := by decide +kernel
private theorem lG42f6 : enlaza baseL lG42.t lG42.d 3 lG42.w := by decide +kernel
private theorem lG42f7 : exporta baseL lG42.k lG42.t lG42.p := by decide +kernel
private theorem sellolG42 : Certifica baseL lG42 :=
  ⟨lG42f0,lG42f1,lG42f2,lG42f3,lG42f4,lG42f5,lG42f6,lG42f7⟩
private theorem lS42 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG42.k lG42.p := sellolG42.ampliar (z.en (by decide +kernel))

private noncomputable def lR42_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-42-0.lc"
private theorem lR42_0ok : lR42_0.todas (comprobarLocal columnas lG42.k lG42.p) := by decide +kernel
private theorem lR42_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR42_0) := locales (lS42 z) lR42_0ok

private noncomputable def lG43 : Grupo := tomaGrupo% "datos/L17-43.serie"
private theorem lG43f0 : lG43.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG43f1 : buscar baseL lG43.b lG43.mascara lG43.t.a lG43.d.a lG43.a := by decide +kernel
private theorem lG43f2 : buscar baseL lG43.b lG43.mascara lG43.t.b lG43.d.b lG43.l := by decide +kernel
private theorem lG43f3 : buscar baseL lG43.b lG43.mascara lG43.t.c lG43.d.c lG43.c := by decide +kernel
private theorem lG43f4 : enlaza baseL lG43.t lG43.d 1 lG43.u := by decide +kernel
private theorem lG43f5 : enlaza baseL lG43.t lG43.d 2 lG43.v := by decide +kernel
private theorem lG43f6 : enlaza baseL lG43.t lG43.d 3 lG43.w := by decide +kernel
private theorem lG43f7 : exporta baseL lG43.k lG43.t lG43.p := by decide +kernel
private theorem sellolG43 : Certifica baseL lG43 :=
  ⟨lG43f0,lG43f1,lG43f2,lG43f3,lG43f4,lG43f5,lG43f6,lG43f7⟩
private theorem lS43 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG43.k lG43.p := sellolG43.ampliar (z.en (by decide +kernel))

private noncomputable def lR43_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-43-0.lc"
private theorem lR43_0ok : lR43_0.todas (comprobarLocal columnas lG43.k lG43.p) := by decide +kernel
private theorem lR43_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR43_0) := locales (lS43 z) lR43_0ok

private noncomputable def lG44 : Grupo := tomaGrupo% "datos/L17-44.serie"
private theorem lG44f0 : lG44.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG44f1 : buscar baseL lG44.b lG44.mascara lG44.t.a lG44.d.a lG44.a := by decide +kernel
private theorem lG44f2 : buscar baseL lG44.b lG44.mascara lG44.t.b lG44.d.b lG44.l := by decide +kernel
private theorem lG44f3 : buscar baseL lG44.b lG44.mascara lG44.t.c lG44.d.c lG44.c := by decide +kernel
private theorem lG44f4 : enlaza baseL lG44.t lG44.d 1 lG44.u := by decide +kernel
private theorem lG44f5 : enlaza baseL lG44.t lG44.d 2 lG44.v := by decide +kernel
private theorem lG44f6 : enlaza baseL lG44.t lG44.d 3 lG44.w := by decide +kernel
private theorem lG44f7 : exporta baseL lG44.k lG44.t lG44.p := by decide +kernel
private theorem sellolG44 : Certifica baseL lG44 :=
  ⟨lG44f0,lG44f1,lG44f2,lG44f3,lG44f4,lG44f5,lG44f6,lG44f7⟩
private theorem lS44 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG44.k lG44.p := sellolG44.ampliar (z.en (by decide +kernel))

private noncomputable def lR44_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-44-0.lc"
private theorem lR44_0ok : lR44_0.todas (comprobarLocal columnas lG44.k lG44.p) := by decide +kernel
private theorem lR44_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR44_0) := locales (lS44 z) lR44_0ok

private noncomputable def lG45 : Grupo := tomaGrupo% "datos/L17-45.serie"
private theorem lG45f0 : lG45.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG45f1 : buscar baseL lG45.b lG45.mascara lG45.t.a lG45.d.a lG45.a := by decide +kernel
private theorem lG45f2 : buscar baseL lG45.b lG45.mascara lG45.t.b lG45.d.b lG45.l := by decide +kernel
private theorem lG45f3 : buscar baseL lG45.b lG45.mascara lG45.t.c lG45.d.c lG45.c := by decide +kernel
private theorem lG45f4 : enlaza baseL lG45.t lG45.d 1 lG45.u := by decide +kernel
private theorem lG45f5 : enlaza baseL lG45.t lG45.d 2 lG45.v := by decide +kernel
private theorem lG45f6 : enlaza baseL lG45.t lG45.d 3 lG45.w := by decide +kernel
private theorem lG45f7 : exporta baseL lG45.k lG45.t lG45.p := by decide +kernel
private theorem sellolG45 : Certifica baseL lG45 :=
  ⟨lG45f0,lG45f1,lG45f2,lG45f3,lG45f4,lG45f5,lG45f6,lG45f7⟩
private theorem lS45 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG45.k lG45.p := sellolG45.ampliar (z.en (by decide +kernel))

private noncomputable def lR45_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-45-0.lc"
private theorem lR45_0ok : lR45_0.todas (comprobarLocal columnas lG45.k lG45.p) := by decide +kernel
private theorem lR45_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR45_0) := locales (lS45 z) lR45_0ok

private noncomputable def lG46 : Grupo := tomaGrupo% "datos/L17-46.serie"
private theorem lG46f0 : lG46.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG46f1 : buscar baseL lG46.b lG46.mascara lG46.t.a lG46.d.a lG46.a := by decide +kernel
private theorem lG46f2 : buscar baseL lG46.b lG46.mascara lG46.t.b lG46.d.b lG46.l := by decide +kernel
private theorem lG46f3 : buscar baseL lG46.b lG46.mascara lG46.t.c lG46.d.c lG46.c := by decide +kernel
private theorem lG46f4 : enlaza baseL lG46.t lG46.d 1 lG46.u := by decide +kernel
private theorem lG46f5 : enlaza baseL lG46.t lG46.d 2 lG46.v := by decide +kernel
private theorem lG46f6 : enlaza baseL lG46.t lG46.d 3 lG46.w := by decide +kernel
private theorem lG46f7 : exporta baseL lG46.k lG46.t lG46.p := by decide +kernel
private theorem sellolG46 : Certifica baseL lG46 :=
  ⟨lG46f0,lG46f1,lG46f2,lG46f3,lG46f4,lG46f5,lG46f6,lG46f7⟩
private theorem lS46 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG46.k lG46.p := sellolG46.ampliar (z.en (by decide +kernel))

private noncomputable def lR46_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-46-0.lc"
private theorem lR46_0ok : lR46_0.todas (comprobarLocal columnas lG46.k lG46.p) := by decide +kernel
private theorem lR46_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR46_0) := locales (lS46 z) lR46_0ok

private noncomputable def lG47 : Grupo := tomaGrupo% "datos/L17-47.serie"
private theorem lG47f0 : lG47.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG47f1 : buscar baseL lG47.b lG47.mascara lG47.t.a lG47.d.a lG47.a := by decide +kernel
private theorem lG47f2 : buscar baseL lG47.b lG47.mascara lG47.t.b lG47.d.b lG47.l := by decide +kernel
private theorem lG47f3 : buscar baseL lG47.b lG47.mascara lG47.t.c lG47.d.c lG47.c := by decide +kernel
private theorem lG47f4 : enlaza baseL lG47.t lG47.d 1 lG47.u := by decide +kernel
private theorem lG47f5 : enlaza baseL lG47.t lG47.d 2 lG47.v := by decide +kernel
private theorem lG47f6 : enlaza baseL lG47.t lG47.d 3 lG47.w := by decide +kernel
private theorem lG47f7 : exporta baseL lG47.k lG47.t lG47.p := by decide +kernel
private theorem sellolG47 : Certifica baseL lG47 :=
  ⟨lG47f0,lG47f1,lG47f2,lG47f3,lG47f4,lG47f5,lG47f6,lG47f7⟩
private theorem lS47 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG47.k lG47.p := sellolG47.ampliar (z.en (by decide +kernel))

private noncomputable def lR47_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-47-0.lc"
private theorem lR47_0ok : lR47_0.todas (comprobarLocal columnas lG47.k lG47.p) := by decide +kernel
private theorem lR47_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR47_0) := locales (lS47 z) lR47_0ok

private noncomputable def lG48 : Grupo := tomaGrupo% "datos/L17-48.serie"
private theorem lG48f0 : lG48.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG48f1 : buscar baseL lG48.b lG48.mascara lG48.t.a lG48.d.a lG48.a := by decide +kernel
private theorem lG48f2 : buscar baseL lG48.b lG48.mascara lG48.t.b lG48.d.b lG48.l := by decide +kernel
private theorem lG48f3 : buscar baseL lG48.b lG48.mascara lG48.t.c lG48.d.c lG48.c := by decide +kernel
private theorem lG48f4 : enlaza baseL lG48.t lG48.d 1 lG48.u := by decide +kernel
private theorem lG48f5 : enlaza baseL lG48.t lG48.d 2 lG48.v := by decide +kernel
private theorem lG48f6 : enlaza baseL lG48.t lG48.d 3 lG48.w := by decide +kernel
private theorem lG48f7 : exporta baseL lG48.k lG48.t lG48.p := by decide +kernel
private theorem sellolG48 : Certifica baseL lG48 :=
  ⟨lG48f0,lG48f1,lG48f2,lG48f3,lG48f4,lG48f5,lG48f6,lG48f7⟩
private theorem lS48 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG48.k lG48.p := sellolG48.ampliar (z.en (by decide +kernel))

private noncomputable def lR48_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-48-0.lc"
private theorem lR48_0ok : lR48_0.todas (comprobarLocal columnas lG48.k lG48.p) := by decide +kernel
private theorem lR48_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR48_0) := locales (lS48 z) lR48_0ok

private noncomputable def lG49 : Grupo := tomaGrupo% "datos/L17-49.serie"
private theorem lG49f0 : lG49.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG49f1 : buscar baseL lG49.b lG49.mascara lG49.t.a lG49.d.a lG49.a := by decide +kernel
private theorem lG49f2 : buscar baseL lG49.b lG49.mascara lG49.t.b lG49.d.b lG49.l := by decide +kernel
private theorem lG49f3 : buscar baseL lG49.b lG49.mascara lG49.t.c lG49.d.c lG49.c := by decide +kernel
private theorem lG49f4 : enlaza baseL lG49.t lG49.d 1 lG49.u := by decide +kernel
private theorem lG49f5 : enlaza baseL lG49.t lG49.d 2 lG49.v := by decide +kernel
private theorem lG49f6 : enlaza baseL lG49.t lG49.d 3 lG49.w := by decide +kernel
private theorem lG49f7 : exporta baseL lG49.k lG49.t lG49.p := by decide +kernel
private theorem sellolG49 : Certifica baseL lG49 :=
  ⟨lG49f0,lG49f1,lG49f2,lG49f3,lG49f4,lG49f5,lG49f6,lG49f7⟩
private theorem lS49 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG49.k lG49.p := sellolG49.ampliar (z.en (by decide +kernel))

private noncomputable def lR49_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-49-0.lc"
private theorem lR49_0ok : lR49_0.todas (comprobarLocal columnas lG49.k lG49.p) := by decide +kernel
private theorem lR49_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR49_0) := locales (lS49 z) lR49_0ok

private noncomputable def lG50 : Grupo := tomaGrupo% "datos/L17-50.serie"
private theorem lG50f0 : lG50.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG50f1 : buscar baseL lG50.b lG50.mascara lG50.t.a lG50.d.a lG50.a := by decide +kernel
private theorem lG50f2 : buscar baseL lG50.b lG50.mascara lG50.t.b lG50.d.b lG50.l := by decide +kernel
private theorem lG50f3 : buscar baseL lG50.b lG50.mascara lG50.t.c lG50.d.c lG50.c := by decide +kernel
private theorem lG50f4 : enlaza baseL lG50.t lG50.d 1 lG50.u := by decide +kernel
private theorem lG50f5 : enlaza baseL lG50.t lG50.d 2 lG50.v := by decide +kernel
private theorem lG50f6 : enlaza baseL lG50.t lG50.d 3 lG50.w := by decide +kernel
private theorem lG50f7 : exporta baseL lG50.k lG50.t lG50.p := by decide +kernel
private theorem sellolG50 : Certifica baseL lG50 :=
  ⟨lG50f0,lG50f1,lG50f2,lG50f3,lG50f4,lG50f5,lG50f6,lG50f7⟩
private theorem lS50 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG50.k lG50.p := sellolG50.ampliar (z.en (by decide +kernel))

private noncomputable def lR50_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-50-0.lc"
private theorem lR50_0ok : lR50_0.todas (comprobarLocal columnas lG50.k lG50.p) := by decide +kernel
private theorem lR50_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR50_0) := locales (lS50 z) lR50_0ok

private noncomputable def lG51 : Grupo := tomaGrupo% "datos/L17-51.serie"
private theorem lG51f0 : lG51.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG51f1 : buscar baseL lG51.b lG51.mascara lG51.t.a lG51.d.a lG51.a := by decide +kernel
private theorem lG51f2 : buscar baseL lG51.b lG51.mascara lG51.t.b lG51.d.b lG51.l := by decide +kernel
private theorem lG51f3 : buscar baseL lG51.b lG51.mascara lG51.t.c lG51.d.c lG51.c := by decide +kernel
private theorem lG51f4 : enlaza baseL lG51.t lG51.d 1 lG51.u := by decide +kernel
private theorem lG51f5 : enlaza baseL lG51.t lG51.d 2 lG51.v := by decide +kernel
private theorem lG51f6 : enlaza baseL lG51.t lG51.d 3 lG51.w := by decide +kernel
private theorem lG51f7 : exporta baseL lG51.k lG51.t lG51.p := by decide +kernel
private theorem sellolG51 : Certifica baseL lG51 :=
  ⟨lG51f0,lG51f1,lG51f2,lG51f3,lG51f4,lG51f5,lG51f6,lG51f7⟩
private theorem lS51 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG51.k lG51.p := sellolG51.ampliar (z.en (by decide +kernel))

private noncomputable def lR51_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-51-0.lc"
private theorem lR51_0ok : lR51_0.todas (comprobarLocal columnas lG51.k lG51.p) := by decide +kernel
private theorem lR51_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR51_0) := locales (lS51 z) lR51_0ok

private noncomputable def lG52 : Grupo := tomaGrupo% "datos/L17-52.serie"
private theorem lG52f0 : lG52.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG52f1 : buscar baseL lG52.b lG52.mascara lG52.t.a lG52.d.a lG52.a := by decide +kernel
private theorem lG52f2 : buscar baseL lG52.b lG52.mascara lG52.t.b lG52.d.b lG52.l := by decide +kernel
private theorem lG52f3 : buscar baseL lG52.b lG52.mascara lG52.t.c lG52.d.c lG52.c := by decide +kernel
private theorem lG52f4 : enlaza baseL lG52.t lG52.d 1 lG52.u := by decide +kernel
private theorem lG52f5 : enlaza baseL lG52.t lG52.d 2 lG52.v := by decide +kernel
private theorem lG52f6 : enlaza baseL lG52.t lG52.d 3 lG52.w := by decide +kernel
private theorem lG52f7 : exporta baseL lG52.k lG52.t lG52.p := by decide +kernel
private theorem sellolG52 : Certifica baseL lG52 :=
  ⟨lG52f0,lG52f1,lG52f2,lG52f3,lG52f4,lG52f5,lG52f6,lG52f7⟩
private theorem lS52 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG52.k lG52.p := sellolG52.ampliar (z.en (by decide +kernel))

private noncomputable def lR52_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-52-0.lc"
private theorem lR52_0ok : lR52_0.todas (comprobarLocal columnas lG52.k lG52.p) := by decide +kernel
private theorem lR52_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR52_0) := locales (lS52 z) lR52_0ok

private noncomputable def lG53 : Grupo := tomaGrupo% "datos/L17-53.serie"
private theorem lG53f0 : lG53.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG53f1 : buscar baseL lG53.b lG53.mascara lG53.t.a lG53.d.a lG53.a := by decide +kernel
private theorem lG53f2 : buscar baseL lG53.b lG53.mascara lG53.t.b lG53.d.b lG53.l := by decide +kernel
private theorem lG53f3 : buscar baseL lG53.b lG53.mascara lG53.t.c lG53.d.c lG53.c := by decide +kernel
private theorem lG53f4 : enlaza baseL lG53.t lG53.d 1 lG53.u := by decide +kernel
private theorem lG53f5 : enlaza baseL lG53.t lG53.d 2 lG53.v := by decide +kernel
private theorem lG53f6 : enlaza baseL lG53.t lG53.d 3 lG53.w := by decide +kernel
private theorem lG53f7 : exporta baseL lG53.k lG53.t lG53.p := by decide +kernel
private theorem sellolG53 : Certifica baseL lG53 :=
  ⟨lG53f0,lG53f1,lG53f2,lG53f3,lG53f4,lG53f5,lG53f6,lG53f7⟩
private theorem lS53 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG53.k lG53.p := sellolG53.ampliar (z.en (by decide +kernel))

private noncomputable def lR53_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-53-0.lc"
private theorem lR53_0ok : lR53_0.todas (comprobarLocal columnas lG53.k lG53.p) := by decide +kernel
private theorem lR53_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR53_0) := locales (lS53 z) lR53_0ok

private noncomputable def lG54 : Grupo := tomaGrupo% "datos/L17-54.serie"
private theorem lG54f0 : lG54.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG54f1 : buscar baseL lG54.b lG54.mascara lG54.t.a lG54.d.a lG54.a := by decide +kernel
private theorem lG54f2 : buscar baseL lG54.b lG54.mascara lG54.t.b lG54.d.b lG54.l := by decide +kernel
private theorem lG54f3 : buscar baseL lG54.b lG54.mascara lG54.t.c lG54.d.c lG54.c := by decide +kernel
private theorem lG54f4 : enlaza baseL lG54.t lG54.d 1 lG54.u := by decide +kernel
private theorem lG54f5 : enlaza baseL lG54.t lG54.d 2 lG54.v := by decide +kernel
private theorem lG54f6 : enlaza baseL lG54.t lG54.d 3 lG54.w := by decide +kernel
private theorem lG54f7 : exporta baseL lG54.k lG54.t lG54.p := by decide +kernel
private theorem sellolG54 : Certifica baseL lG54 :=
  ⟨lG54f0,lG54f1,lG54f2,lG54f3,lG54f4,lG54f5,lG54f6,lG54f7⟩
private theorem lS54 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG54.k lG54.p := sellolG54.ampliar (z.en (by decide +kernel))

private noncomputable def lR54_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-54-0.lc"
private theorem lR54_0ok : lR54_0.todas (comprobarLocal columnas lG54.k lG54.p) := by decide +kernel
private theorem lR54_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR54_0) := locales (lS54 z) lR54_0ok

private noncomputable def lG55 : Grupo := tomaGrupo% "datos/L17-55.serie"
private theorem lG55f0 : lG55.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG55f1 : buscar baseL lG55.b lG55.mascara lG55.t.a lG55.d.a lG55.a := by decide +kernel
private theorem lG55f2 : buscar baseL lG55.b lG55.mascara lG55.t.b lG55.d.b lG55.l := by decide +kernel
private theorem lG55f3 : buscar baseL lG55.b lG55.mascara lG55.t.c lG55.d.c lG55.c := by decide +kernel
private theorem lG55f4 : enlaza baseL lG55.t lG55.d 1 lG55.u := by decide +kernel
private theorem lG55f5 : enlaza baseL lG55.t lG55.d 2 lG55.v := by decide +kernel
private theorem lG55f6 : enlaza baseL lG55.t lG55.d 3 lG55.w := by decide +kernel
private theorem lG55f7 : exporta baseL lG55.k lG55.t lG55.p := by decide +kernel
private theorem sellolG55 : Certifica baseL lG55 :=
  ⟨lG55f0,lG55f1,lG55f2,lG55f3,lG55f4,lG55f5,lG55f6,lG55f7⟩
private theorem lS55 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG55.k lG55.p := sellolG55.ampliar (z.en (by decide +kernel))

private noncomputable def lR55_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-55-0.lc"
private theorem lR55_0ok : lR55_0.todas (comprobarLocal columnas lG55.k lG55.p) := by decide +kernel
private theorem lR55_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR55_0) := locales (lS55 z) lR55_0ok

private noncomputable def lG56 : Grupo := tomaGrupo% "datos/L17-56.serie"
private theorem lG56f0 : lG56.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG56f1 : buscar baseL lG56.b lG56.mascara lG56.t.a lG56.d.a lG56.a := by decide +kernel
private theorem lG56f2 : buscar baseL lG56.b lG56.mascara lG56.t.b lG56.d.b lG56.l := by decide +kernel
private theorem lG56f3 : buscar baseL lG56.b lG56.mascara lG56.t.c lG56.d.c lG56.c := by decide +kernel
private theorem lG56f4 : enlaza baseL lG56.t lG56.d 1 lG56.u := by decide +kernel
private theorem lG56f5 : enlaza baseL lG56.t lG56.d 2 lG56.v := by decide +kernel
private theorem lG56f6 : enlaza baseL lG56.t lG56.d 3 lG56.w := by decide +kernel
private theorem lG56f7 : exporta baseL lG56.k lG56.t lG56.p := by decide +kernel
private theorem sellolG56 : Certifica baseL lG56 :=
  ⟨lG56f0,lG56f1,lG56f2,lG56f3,lG56f4,lG56f5,lG56f6,lG56f7⟩
private theorem lS56 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG56.k lG56.p := sellolG56.ampliar (z.en (by decide +kernel))

private noncomputable def lR56_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-56-0.lc"
private theorem lR56_0ok : lR56_0.todas (comprobarLocal columnas lG56.k lG56.p) := by decide +kernel
private theorem lR56_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR56_0) := locales (lS56 z) lR56_0ok

private noncomputable def lG57 : Grupo := tomaGrupo% "datos/L17-57.serie"
private theorem lG57f0 : lG57.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG57f1 : buscar baseL lG57.b lG57.mascara lG57.t.a lG57.d.a lG57.a := by decide +kernel
private theorem lG57f2 : buscar baseL lG57.b lG57.mascara lG57.t.b lG57.d.b lG57.l := by decide +kernel
private theorem lG57f3 : buscar baseL lG57.b lG57.mascara lG57.t.c lG57.d.c lG57.c := by decide +kernel
private theorem lG57f4 : enlaza baseL lG57.t lG57.d 1 lG57.u := by decide +kernel
private theorem lG57f5 : enlaza baseL lG57.t lG57.d 2 lG57.v := by decide +kernel
private theorem lG57f6 : enlaza baseL lG57.t lG57.d 3 lG57.w := by decide +kernel
private theorem lG57f7 : exporta baseL lG57.k lG57.t lG57.p := by decide +kernel
private theorem sellolG57 : Certifica baseL lG57 :=
  ⟨lG57f0,lG57f1,lG57f2,lG57f3,lG57f4,lG57f5,lG57f6,lG57f7⟩
private theorem lS57 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG57.k lG57.p := sellolG57.ampliar (z.en (by decide +kernel))

private noncomputable def lR57_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-57-0.lc"
private theorem lR57_0ok : lR57_0.todas (comprobarLocal columnas lG57.k lG57.p) := by decide +kernel
private theorem lR57_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR57_0) := locales (lS57 z) lR57_0ok

private noncomputable def lG58 : Grupo := tomaGrupo% "datos/L17-58.serie"
private theorem lG58f0 : lG58.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG58f1 : buscar baseL lG58.b lG58.mascara lG58.t.a lG58.d.a lG58.a := by decide +kernel
private theorem lG58f2 : buscar baseL lG58.b lG58.mascara lG58.t.b lG58.d.b lG58.l := by decide +kernel
private theorem lG58f3 : buscar baseL lG58.b lG58.mascara lG58.t.c lG58.d.c lG58.c := by decide +kernel
private theorem lG58f4 : enlaza baseL lG58.t lG58.d 1 lG58.u := by decide +kernel
private theorem lG58f5 : enlaza baseL lG58.t lG58.d 2 lG58.v := by decide +kernel
private theorem lG58f6 : enlaza baseL lG58.t lG58.d 3 lG58.w := by decide +kernel
private theorem lG58f7 : exporta baseL lG58.k lG58.t lG58.p := by decide +kernel
private theorem sellolG58 : Certifica baseL lG58 :=
  ⟨lG58f0,lG58f1,lG58f2,lG58f3,lG58f4,lG58f5,lG58f6,lG58f7⟩
private theorem lS58 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG58.k lG58.p := sellolG58.ampliar (z.en (by decide +kernel))

private noncomputable def lR58_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-58-0.lc"
private theorem lR58_0ok : lR58_0.todas (comprobarLocal columnas lG58.k lG58.p) := by decide +kernel
private theorem lR58_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR58_0) := locales (lS58 z) lR58_0ok

private noncomputable def lG59 : Grupo := tomaGrupo% "datos/L17-59.serie"
private theorem lG59f0 : lG59.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG59f1 : buscar baseL lG59.b lG59.mascara lG59.t.a lG59.d.a lG59.a := by decide +kernel
private theorem lG59f2 : buscar baseL lG59.b lG59.mascara lG59.t.b lG59.d.b lG59.l := by decide +kernel
private theorem lG59f3 : buscar baseL lG59.b lG59.mascara lG59.t.c lG59.d.c lG59.c := by decide +kernel
private theorem lG59f4 : enlaza baseL lG59.t lG59.d 1 lG59.u := by decide +kernel
private theorem lG59f5 : enlaza baseL lG59.t lG59.d 2 lG59.v := by decide +kernel
private theorem lG59f6 : enlaza baseL lG59.t lG59.d 3 lG59.w := by decide +kernel
private theorem lG59f7 : exporta baseL lG59.k lG59.t lG59.p := by decide +kernel
private theorem sellolG59 : Certifica baseL lG59 :=
  ⟨lG59f0,lG59f1,lG59f2,lG59f3,lG59f4,lG59f5,lG59f6,lG59f7⟩
private theorem lS59 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG59.k lG59.p := sellolG59.ampliar (z.en (by decide +kernel))

private noncomputable def lR59_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-59-0.lc"
private theorem lR59_0ok : lR59_0.todas (comprobarLocal columnas lG59.k lG59.p) := by decide +kernel
private theorem lR59_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR59_0) := locales (lS59 z) lR59_0ok

private noncomputable def lG60 : Grupo := tomaGrupo% "datos/L17-60.serie"
private theorem lG60f0 : lG60.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG60f1 : buscar baseL lG60.b lG60.mascara lG60.t.a lG60.d.a lG60.a := by decide +kernel
private theorem lG60f2 : buscar baseL lG60.b lG60.mascara lG60.t.b lG60.d.b lG60.l := by decide +kernel
private theorem lG60f3 : buscar baseL lG60.b lG60.mascara lG60.t.c lG60.d.c lG60.c := by decide +kernel
private theorem lG60f4 : enlaza baseL lG60.t lG60.d 1 lG60.u := by decide +kernel
private theorem lG60f5 : enlaza baseL lG60.t lG60.d 2 lG60.v := by decide +kernel
private theorem lG60f6 : enlaza baseL lG60.t lG60.d 3 lG60.w := by decide +kernel
private theorem lG60f7 : exporta baseL lG60.k lG60.t lG60.p := by decide +kernel
private theorem sellolG60 : Certifica baseL lG60 :=
  ⟨lG60f0,lG60f1,lG60f2,lG60f3,lG60f4,lG60f5,lG60f6,lG60f7⟩
private theorem lS60 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG60.k lG60.p := sellolG60.ampliar (z.en (by decide +kernel))

private noncomputable def lR60_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-60-0.lc"
private theorem lR60_0ok : lR60_0.todas (comprobarLocal columnas lG60.k lG60.p) := by decide +kernel
private theorem lR60_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR60_0) := locales (lS60 z) lR60_0ok

private noncomputable def lG61 : Grupo := tomaGrupo% "datos/L17-61.serie"
private theorem lG61f0 : lG61.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG61f1 : buscar baseL lG61.b lG61.mascara lG61.t.a lG61.d.a lG61.a := by decide +kernel
private theorem lG61f2 : buscar baseL lG61.b lG61.mascara lG61.t.b lG61.d.b lG61.l := by decide +kernel
private theorem lG61f3 : buscar baseL lG61.b lG61.mascara lG61.t.c lG61.d.c lG61.c := by decide +kernel
private theorem lG61f4 : enlaza baseL lG61.t lG61.d 1 lG61.u := by decide +kernel
private theorem lG61f5 : enlaza baseL lG61.t lG61.d 2 lG61.v := by decide +kernel
private theorem lG61f6 : enlaza baseL lG61.t lG61.d 3 lG61.w := by decide +kernel
private theorem lG61f7 : exporta baseL lG61.k lG61.t lG61.p := by decide +kernel
private theorem sellolG61 : Certifica baseL lG61 :=
  ⟨lG61f0,lG61f1,lG61f2,lG61f3,lG61f4,lG61f5,lG61f6,lG61f7⟩
private theorem lS61 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG61.k lG61.p := sellolG61.ampliar (z.en (by decide +kernel))

private noncomputable def lR61_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-61-0.lc"
private theorem lR61_0ok : lR61_0.todas (comprobarLocal columnas lG61.k lG61.p) := by decide +kernel
private theorem lR61_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR61_0) := locales (lS61 z) lR61_0ok

private noncomputable def lG62 : Grupo := tomaGrupo% "datos/L17-62.serie"
private theorem lG62f0 : lG62.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG62f1 : buscar baseL lG62.b lG62.mascara lG62.t.a lG62.d.a lG62.a := by decide +kernel
private theorem lG62f2 : buscar baseL lG62.b lG62.mascara lG62.t.b lG62.d.b lG62.l := by decide +kernel
private theorem lG62f3 : buscar baseL lG62.b lG62.mascara lG62.t.c lG62.d.c lG62.c := by decide +kernel
private theorem lG62f4 : enlaza baseL lG62.t lG62.d 1 lG62.u := by decide +kernel
private theorem lG62f5 : enlaza baseL lG62.t lG62.d 2 lG62.v := by decide +kernel
private theorem lG62f6 : enlaza baseL lG62.t lG62.d 3 lG62.w := by decide +kernel
private theorem lG62f7 : exporta baseL lG62.k lG62.t lG62.p := by decide +kernel
private theorem sellolG62 : Certifica baseL lG62 :=
  ⟨lG62f0,lG62f1,lG62f2,lG62f3,lG62f4,lG62f5,lG62f6,lG62f7⟩
private theorem lS62 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG62.k lG62.p := sellolG62.ampliar (z.en (by decide +kernel))

private noncomputable def lR62_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-62-0.lc"
private theorem lR62_0ok : lR62_0.todas (comprobarLocal columnas lG62.k lG62.p) := by decide +kernel
private theorem lR62_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR62_0) := locales (lS62 z) lR62_0ok

private noncomputable def lG63 : Grupo := tomaGrupo% "datos/L17-63.serie"
private theorem lG63f0 : lG63.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG63f1 : buscar baseL lG63.b lG63.mascara lG63.t.a lG63.d.a lG63.a := by decide +kernel
private theorem lG63f2 : buscar baseL lG63.b lG63.mascara lG63.t.b lG63.d.b lG63.l := by decide +kernel
private theorem lG63f3 : buscar baseL lG63.b lG63.mascara lG63.t.c lG63.d.c lG63.c := by decide +kernel
private theorem lG63f4 : enlaza baseL lG63.t lG63.d 1 lG63.u := by decide +kernel
private theorem lG63f5 : enlaza baseL lG63.t lG63.d 2 lG63.v := by decide +kernel
private theorem lG63f6 : enlaza baseL lG63.t lG63.d 3 lG63.w := by decide +kernel
private theorem lG63f7 : exporta baseL lG63.k lG63.t lG63.p := by decide +kernel
private theorem sellolG63 : Certifica baseL lG63 :=
  ⟨lG63f0,lG63f1,lG63f2,lG63f3,lG63f4,lG63f5,lG63f6,lG63f7⟩
private theorem lS63 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG63.k lG63.p := sellolG63.ampliar (z.en (by decide +kernel))

private noncomputable def lR63_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-63-0.lc"
private theorem lR63_0ok : lR63_0.todas (comprobarLocal columnas lG63.k lG63.p) := by decide +kernel
private theorem lR63_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR63_0) := locales (lS63 z) lR63_0ok

private noncomputable def lG64 : Grupo := tomaGrupo% "datos/L17-64.serie"
private theorem lG64f0 : lG64.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG64f1 : buscar baseL lG64.b lG64.mascara lG64.t.a lG64.d.a lG64.a := by decide +kernel
private theorem lG64f2 : buscar baseL lG64.b lG64.mascara lG64.t.b lG64.d.b lG64.l := by decide +kernel
private theorem lG64f3 : buscar baseL lG64.b lG64.mascara lG64.t.c lG64.d.c lG64.c := by decide +kernel
private theorem lG64f4 : enlaza baseL lG64.t lG64.d 1 lG64.u := by decide +kernel
private theorem lG64f5 : enlaza baseL lG64.t lG64.d 2 lG64.v := by decide +kernel
private theorem lG64f6 : enlaza baseL lG64.t lG64.d 3 lG64.w := by decide +kernel
private theorem lG64f7 : exporta baseL lG64.k lG64.t lG64.p := by decide +kernel
private theorem sellolG64 : Certifica baseL lG64 :=
  ⟨lG64f0,lG64f1,lG64f2,lG64f3,lG64f4,lG64f5,lG64f6,lG64f7⟩
private theorem lS64 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG64.k lG64.p := sellolG64.ampliar (z.en (by decide +kernel))

private noncomputable def lR64_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-64-0.lc"
private theorem lR64_0ok : lR64_0.todas (comprobarLocal columnas lG64.k lG64.p) := by decide +kernel
private theorem lR64_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR64_0) := locales (lS64 z) lR64_0ok

private noncomputable def lG65 : Grupo := tomaGrupo% "datos/L17-65.serie"
private theorem lG65f0 : lG65.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG65f1 : buscar baseL lG65.b lG65.mascara lG65.t.a lG65.d.a lG65.a := by decide +kernel
private theorem lG65f2 : buscar baseL lG65.b lG65.mascara lG65.t.b lG65.d.b lG65.l := by decide +kernel
private theorem lG65f3 : buscar baseL lG65.b lG65.mascara lG65.t.c lG65.d.c lG65.c := by decide +kernel
private theorem lG65f4 : enlaza baseL lG65.t lG65.d 1 lG65.u := by decide +kernel
private theorem lG65f5 : enlaza baseL lG65.t lG65.d 2 lG65.v := by decide +kernel
private theorem lG65f6 : enlaza baseL lG65.t lG65.d 3 lG65.w := by decide +kernel
private theorem lG65f7 : exporta baseL lG65.k lG65.t lG65.p := by decide +kernel
private theorem sellolG65 : Certifica baseL lG65 :=
  ⟨lG65f0,lG65f1,lG65f2,lG65f3,lG65f4,lG65f5,lG65f6,lG65f7⟩
private theorem lS65 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG65.k lG65.p := sellolG65.ampliar (z.en (by decide +kernel))

private noncomputable def lR65_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-65-0.lc"
private theorem lR65_0ok : lR65_0.todas (comprobarLocal columnas lG65.k lG65.p) := by decide +kernel
private theorem lR65_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR65_0) := locales (lS65 z) lR65_0ok

private noncomputable def lG66 : Grupo := tomaGrupo% "datos/L17-66.serie"
private theorem lG66f0 : lG66.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG66f1 : buscar baseL lG66.b lG66.mascara lG66.t.a lG66.d.a lG66.a := by decide +kernel
private theorem lG66f2 : buscar baseL lG66.b lG66.mascara lG66.t.b lG66.d.b lG66.l := by decide +kernel
private theorem lG66f3 : buscar baseL lG66.b lG66.mascara lG66.t.c lG66.d.c lG66.c := by decide +kernel
private theorem lG66f4 : enlaza baseL lG66.t lG66.d 1 lG66.u := by decide +kernel
private theorem lG66f5 : enlaza baseL lG66.t lG66.d 2 lG66.v := by decide +kernel
private theorem lG66f6 : enlaza baseL lG66.t lG66.d 3 lG66.w := by decide +kernel
private theorem lG66f7 : exporta baseL lG66.k lG66.t lG66.p := by decide +kernel
private theorem sellolG66 : Certifica baseL lG66 :=
  ⟨lG66f0,lG66f1,lG66f2,lG66f3,lG66f4,lG66f5,lG66f6,lG66f7⟩
private theorem lS66 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG66.k lG66.p := sellolG66.ampliar (z.en (by decide +kernel))

private noncomputable def lR66_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-66-0.lc"
private theorem lR66_0ok : lR66_0.todas (comprobarLocal columnas lG66.k lG66.p) := by decide +kernel
private theorem lR66_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR66_0) := locales (lS66 z) lR66_0ok

private noncomputable def lG67 : Grupo := tomaGrupo% "datos/L17-67.serie"
private theorem lG67f0 : lG67.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG67f1 : buscar baseL lG67.b lG67.mascara lG67.t.a lG67.d.a lG67.a := by decide +kernel
private theorem lG67f2 : buscar baseL lG67.b lG67.mascara lG67.t.b lG67.d.b lG67.l := by decide +kernel
private theorem lG67f3 : buscar baseL lG67.b lG67.mascara lG67.t.c lG67.d.c lG67.c := by decide +kernel
private theorem lG67f4 : enlaza baseL lG67.t lG67.d 1 lG67.u := by decide +kernel
private theorem lG67f5 : enlaza baseL lG67.t lG67.d 2 lG67.v := by decide +kernel
private theorem lG67f6 : enlaza baseL lG67.t lG67.d 3 lG67.w := by decide +kernel
private theorem lG67f7 : exporta baseL lG67.k lG67.t lG67.p := by decide +kernel
private theorem sellolG67 : Certifica baseL lG67 :=
  ⟨lG67f0,lG67f1,lG67f2,lG67f3,lG67f4,lG67f5,lG67f6,lG67f7⟩
private theorem lS67 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG67.k lG67.p := sellolG67.ampliar (z.en (by decide +kernel))

private noncomputable def lR67_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-67-0.lc"
private theorem lR67_0ok : lR67_0.todas (comprobarLocal columnas lG67.k lG67.p) := by decide +kernel
private theorem lR67_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR67_0) := locales (lS67 z) lR67_0ok

private noncomputable def lG68 : Grupo := tomaGrupo% "datos/L17-68.serie"
private theorem lG68f0 : lG68.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG68f1 : buscar baseL lG68.b lG68.mascara lG68.t.a lG68.d.a lG68.a := by decide +kernel
private theorem lG68f2 : buscar baseL lG68.b lG68.mascara lG68.t.b lG68.d.b lG68.l := by decide +kernel
private theorem lG68f3 : buscar baseL lG68.b lG68.mascara lG68.t.c lG68.d.c lG68.c := by decide +kernel
private theorem lG68f4 : enlaza baseL lG68.t lG68.d 1 lG68.u := by decide +kernel
private theorem lG68f5 : enlaza baseL lG68.t lG68.d 2 lG68.v := by decide +kernel
private theorem lG68f6 : enlaza baseL lG68.t lG68.d 3 lG68.w := by decide +kernel
private theorem lG68f7 : exporta baseL lG68.k lG68.t lG68.p := by decide +kernel
private theorem sellolG68 : Certifica baseL lG68 :=
  ⟨lG68f0,lG68f1,lG68f2,lG68f3,lG68f4,lG68f5,lG68f6,lG68f7⟩
private theorem lS68 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG68.k lG68.p := sellolG68.ampliar (z.en (by decide +kernel))

private noncomputable def lR68_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-68-0.lc"
private theorem lR68_0ok : lR68_0.todas (comprobarLocal columnas lG68.k lG68.p) := by decide +kernel
private theorem lR68_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR68_0) := locales (lS68 z) lR68_0ok

private noncomputable def lG69 : Grupo := tomaGrupo% "datos/L17-69.serie"
private theorem lG69f0 : lG69.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG69f1 : buscar baseL lG69.b lG69.mascara lG69.t.a lG69.d.a lG69.a := by decide +kernel
private theorem lG69f2 : buscar baseL lG69.b lG69.mascara lG69.t.b lG69.d.b lG69.l := by decide +kernel
private theorem lG69f3 : buscar baseL lG69.b lG69.mascara lG69.t.c lG69.d.c lG69.c := by decide +kernel
private theorem lG69f4 : enlaza baseL lG69.t lG69.d 1 lG69.u := by decide +kernel
private theorem lG69f5 : enlaza baseL lG69.t lG69.d 2 lG69.v := by decide +kernel
private theorem lG69f6 : enlaza baseL lG69.t lG69.d 3 lG69.w := by decide +kernel
private theorem lG69f7 : exporta baseL lG69.k lG69.t lG69.p := by decide +kernel
private theorem sellolG69 : Certifica baseL lG69 :=
  ⟨lG69f0,lG69f1,lG69f2,lG69f3,lG69f4,lG69f5,lG69f6,lG69f7⟩
private theorem lS69 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG69.k lG69.p := sellolG69.ampliar (z.en (by decide +kernel))

private noncomputable def lR69_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-69-0.lc"
private theorem lR69_0ok : lR69_0.todas (comprobarLocal columnas lG69.k lG69.p) := by decide +kernel
private theorem lR69_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR69_0) := locales (lS69 z) lR69_0ok

private noncomputable def lG70 : Grupo := tomaGrupo% "datos/L17-70.serie"
private theorem lG70f0 : lG70.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG70f1 : buscar baseL lG70.b lG70.mascara lG70.t.a lG70.d.a lG70.a := by decide +kernel
private theorem lG70f2 : buscar baseL lG70.b lG70.mascara lG70.t.b lG70.d.b lG70.l := by decide +kernel
private theorem lG70f3 : buscar baseL lG70.b lG70.mascara lG70.t.c lG70.d.c lG70.c := by decide +kernel
private theorem lG70f4 : enlaza baseL lG70.t lG70.d 1 lG70.u := by decide +kernel
private theorem lG70f5 : enlaza baseL lG70.t lG70.d 2 lG70.v := by decide +kernel
private theorem lG70f6 : enlaza baseL lG70.t lG70.d 3 lG70.w := by decide +kernel
private theorem lG70f7 : exporta baseL lG70.k lG70.t lG70.p := by decide +kernel
private theorem sellolG70 : Certifica baseL lG70 :=
  ⟨lG70f0,lG70f1,lG70f2,lG70f3,lG70f4,lG70f5,lG70f6,lG70f7⟩
private theorem lS70 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG70.k lG70.p := sellolG70.ampliar (z.en (by decide +kernel))

private noncomputable def lR70_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-70-0.lc"
private theorem lR70_0ok : lR70_0.todas (comprobarLocal columnas lG70.k lG70.p) := by decide +kernel
private theorem lR70_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR70_0) := locales (lS70 z) lR70_0ok

private noncomputable def lG71 : Grupo := tomaGrupo% "datos/L17-71.serie"
private theorem lG71f0 : lG71.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG71f1 : buscar baseL lG71.b lG71.mascara lG71.t.a lG71.d.a lG71.a := by decide +kernel
private theorem lG71f2 : buscar baseL lG71.b lG71.mascara lG71.t.b lG71.d.b lG71.l := by decide +kernel
private theorem lG71f3 : buscar baseL lG71.b lG71.mascara lG71.t.c lG71.d.c lG71.c := by decide +kernel
private theorem lG71f4 : enlaza baseL lG71.t lG71.d 1 lG71.u := by decide +kernel
private theorem lG71f5 : enlaza baseL lG71.t lG71.d 2 lG71.v := by decide +kernel
private theorem lG71f6 : enlaza baseL lG71.t lG71.d 3 lG71.w := by decide +kernel
private theorem lG71f7 : exporta baseL lG71.k lG71.t lG71.p := by decide +kernel
private theorem sellolG71 : Certifica baseL lG71 :=
  ⟨lG71f0,lG71f1,lG71f2,lG71f3,lG71f4,lG71f5,lG71f6,lG71f7⟩
private theorem lS71 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG71.k lG71.p := sellolG71.ampliar (z.en (by decide +kernel))

private noncomputable def lR71_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-71-0.lc"
private theorem lR71_0ok : lR71_0.todas (comprobarLocal columnas lG71.k lG71.p) := by decide +kernel
private theorem lR71_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR71_0) := locales (lS71 z) lR71_0ok

private noncomputable def lG72 : Grupo := tomaGrupo% "datos/L17-72.serie"
private theorem lG72f0 : lG72.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG72f1 : buscar baseL lG72.b lG72.mascara lG72.t.a lG72.d.a lG72.a := by decide +kernel
private theorem lG72f2 : buscar baseL lG72.b lG72.mascara lG72.t.b lG72.d.b lG72.l := by decide +kernel
private theorem lG72f3 : buscar baseL lG72.b lG72.mascara lG72.t.c lG72.d.c lG72.c := by decide +kernel
private theorem lG72f4 : enlaza baseL lG72.t lG72.d 1 lG72.u := by decide +kernel
private theorem lG72f5 : enlaza baseL lG72.t lG72.d 2 lG72.v := by decide +kernel
private theorem lG72f6 : enlaza baseL lG72.t lG72.d 3 lG72.w := by decide +kernel
private theorem lG72f7 : exporta baseL lG72.k lG72.t lG72.p := by decide +kernel
private theorem sellolG72 : Certifica baseL lG72 :=
  ⟨lG72f0,lG72f1,lG72f2,lG72f3,lG72f4,lG72f5,lG72f6,lG72f7⟩
private theorem lS72 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG72.k lG72.p := sellolG72.ampliar (z.en (by decide +kernel))

private noncomputable def lR72_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-72-0.lc"
private theorem lR72_0ok : lR72_0.todas (comprobarLocal columnas lG72.k lG72.p) := by decide +kernel
private theorem lR72_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR72_0) := locales (lS72 z) lR72_0ok

private noncomputable def lG73 : Grupo := tomaGrupo% "datos/L17-73.serie"
private theorem lG73f0 : lG73.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG73f1 : buscar baseL lG73.b lG73.mascara lG73.t.a lG73.d.a lG73.a := by decide +kernel
private theorem lG73f2 : buscar baseL lG73.b lG73.mascara lG73.t.b lG73.d.b lG73.l := by decide +kernel
private theorem lG73f3 : buscar baseL lG73.b lG73.mascara lG73.t.c lG73.d.c lG73.c := by decide +kernel
private theorem lG73f4 : enlaza baseL lG73.t lG73.d 1 lG73.u := by decide +kernel
private theorem lG73f5 : enlaza baseL lG73.t lG73.d 2 lG73.v := by decide +kernel
private theorem lG73f6 : enlaza baseL lG73.t lG73.d 3 lG73.w := by decide +kernel
private theorem lG73f7 : exporta baseL lG73.k lG73.t lG73.p := by decide +kernel
private theorem sellolG73 : Certifica baseL lG73 :=
  ⟨lG73f0,lG73f1,lG73f2,lG73f3,lG73f4,lG73f5,lG73f6,lG73f7⟩
private theorem lS73 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG73.k lG73.p := sellolG73.ampliar (z.en (by decide +kernel))

private noncomputable def lR73_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-73-0.lc"
private theorem lR73_0ok : lR73_0.todas (comprobarLocal columnas lG73.k lG73.p) := by decide +kernel
private theorem lR73_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR73_0) := locales (lS73 z) lR73_0ok

private noncomputable def lG74 : Grupo := tomaGrupo% "datos/L17-74.serie"
private theorem lG74f0 : lG74.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG74f1 : buscar baseL lG74.b lG74.mascara lG74.t.a lG74.d.a lG74.a := by decide +kernel
private theorem lG74f2 : buscar baseL lG74.b lG74.mascara lG74.t.b lG74.d.b lG74.l := by decide +kernel
private theorem lG74f3 : buscar baseL lG74.b lG74.mascara lG74.t.c lG74.d.c lG74.c := by decide +kernel
private theorem lG74f4 : enlaza baseL lG74.t lG74.d 1 lG74.u := by decide +kernel
private theorem lG74f5 : enlaza baseL lG74.t lG74.d 2 lG74.v := by decide +kernel
private theorem lG74f6 : enlaza baseL lG74.t lG74.d 3 lG74.w := by decide +kernel
private theorem lG74f7 : exporta baseL lG74.k lG74.t lG74.p := by decide +kernel
private theorem sellolG74 : Certifica baseL lG74 :=
  ⟨lG74f0,lG74f1,lG74f2,lG74f3,lG74f4,lG74f5,lG74f6,lG74f7⟩
private theorem lS74 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG74.k lG74.p := sellolG74.ampliar (z.en (by decide +kernel))

private noncomputable def lR74_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-74-0.lc"
private theorem lR74_0ok : lR74_0.todas (comprobarLocal columnas lG74.k lG74.p) := by decide +kernel
private theorem lR74_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR74_0) := locales (lS74 z) lR74_0ok

private noncomputable def lG75 : Grupo := tomaGrupo% "datos/L17-75.serie"
private theorem lG75f0 : lG75.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG75f1 : buscar baseL lG75.b lG75.mascara lG75.t.a lG75.d.a lG75.a := by decide +kernel
private theorem lG75f2 : buscar baseL lG75.b lG75.mascara lG75.t.b lG75.d.b lG75.l := by decide +kernel
private theorem lG75f3 : buscar baseL lG75.b lG75.mascara lG75.t.c lG75.d.c lG75.c := by decide +kernel
private theorem lG75f4 : enlaza baseL lG75.t lG75.d 1 lG75.u := by decide +kernel
private theorem lG75f5 : enlaza baseL lG75.t lG75.d 2 lG75.v := by decide +kernel
private theorem lG75f6 : enlaza baseL lG75.t lG75.d 3 lG75.w := by decide +kernel
private theorem lG75f7 : exporta baseL lG75.k lG75.t lG75.p := by decide +kernel
private theorem sellolG75 : Certifica baseL lG75 :=
  ⟨lG75f0,lG75f1,lG75f2,lG75f3,lG75f4,lG75f5,lG75f6,lG75f7⟩
private theorem lS75 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG75.k lG75.p := sellolG75.ampliar (z.en (by decide +kernel))

private noncomputable def lR75_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-75-0.lc"
private theorem lR75_0ok : lR75_0.todas (comprobarLocal columnas lG75.k lG75.p) := by decide +kernel
private theorem lR75_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR75_0) := locales (lS75 z) lR75_0ok

private noncomputable def lG76 : Grupo := tomaGrupo% "datos/L17-76.serie"
private theorem lG76f0 : lG76.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG76f1 : buscar baseL lG76.b lG76.mascara lG76.t.a lG76.d.a lG76.a := by decide +kernel
private theorem lG76f2 : buscar baseL lG76.b lG76.mascara lG76.t.b lG76.d.b lG76.l := by decide +kernel
private theorem lG76f3 : buscar baseL lG76.b lG76.mascara lG76.t.c lG76.d.c lG76.c := by decide +kernel
private theorem lG76f4 : enlaza baseL lG76.t lG76.d 1 lG76.u := by decide +kernel
private theorem lG76f5 : enlaza baseL lG76.t lG76.d 2 lG76.v := by decide +kernel
private theorem lG76f6 : enlaza baseL lG76.t lG76.d 3 lG76.w := by decide +kernel
private theorem lG76f7 : exporta baseL lG76.k lG76.t lG76.p := by decide +kernel
private theorem sellolG76 : Certifica baseL lG76 :=
  ⟨lG76f0,lG76f1,lG76f2,lG76f3,lG76f4,lG76f5,lG76f6,lG76f7⟩
private theorem lS76 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG76.k lG76.p := sellolG76.ampliar (z.en (by decide +kernel))

private noncomputable def lR76_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-76-0.lc"
private theorem lR76_0ok : lR76_0.todas (comprobarLocal columnas lG76.k lG76.p) := by decide +kernel
private theorem lR76_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR76_0) := locales (lS76 z) lR76_0ok

private noncomputable def lG77 : Grupo := tomaGrupo% "datos/L17-77.serie"
private theorem lG77f0 : lG77.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG77f1 : buscar baseL lG77.b lG77.mascara lG77.t.a lG77.d.a lG77.a := by decide +kernel
private theorem lG77f2 : buscar baseL lG77.b lG77.mascara lG77.t.b lG77.d.b lG77.l := by decide +kernel
private theorem lG77f3 : buscar baseL lG77.b lG77.mascara lG77.t.c lG77.d.c lG77.c := by decide +kernel
private theorem lG77f4 : enlaza baseL lG77.t lG77.d 1 lG77.u := by decide +kernel
private theorem lG77f5 : enlaza baseL lG77.t lG77.d 2 lG77.v := by decide +kernel
private theorem lG77f6 : enlaza baseL lG77.t lG77.d 3 lG77.w := by decide +kernel
private theorem lG77f7 : exporta baseL lG77.k lG77.t lG77.p := by decide +kernel
private theorem sellolG77 : Certifica baseL lG77 :=
  ⟨lG77f0,lG77f1,lG77f2,lG77f3,lG77f4,lG77f5,lG77f6,lG77f7⟩
private theorem lS77 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG77.k lG77.p := sellolG77.ampliar (z.en (by decide +kernel))

private noncomputable def lR77_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-77-0.lc"
private theorem lR77_0ok : lR77_0.todas (comprobarLocal columnas lG77.k lG77.p) := by decide +kernel
private theorem lR77_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR77_0) := locales (lS77 z) lR77_0ok

private noncomputable def lG78 : Grupo := tomaGrupo% "datos/L17-78.serie"
private theorem lG78f0 : lG78.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG78f1 : buscar baseL lG78.b lG78.mascara lG78.t.a lG78.d.a lG78.a := by decide +kernel
private theorem lG78f2 : buscar baseL lG78.b lG78.mascara lG78.t.b lG78.d.b lG78.l := by decide +kernel
private theorem lG78f3 : buscar baseL lG78.b lG78.mascara lG78.t.c lG78.d.c lG78.c := by decide +kernel
private theorem lG78f4 : enlaza baseL lG78.t lG78.d 1 lG78.u := by decide +kernel
private theorem lG78f5 : enlaza baseL lG78.t lG78.d 2 lG78.v := by decide +kernel
private theorem lG78f6 : enlaza baseL lG78.t lG78.d 3 lG78.w := by decide +kernel
private theorem lG78f7 : exporta baseL lG78.k lG78.t lG78.p := by decide +kernel
private theorem sellolG78 : Certifica baseL lG78 :=
  ⟨lG78f0,lG78f1,lG78f2,lG78f3,lG78f4,lG78f5,lG78f6,lG78f7⟩
private theorem lS78 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG78.k lG78.p := sellolG78.ampliar (z.en (by decide +kernel))

private noncomputable def lR78_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-78-0.lc"
private theorem lR78_0ok : lR78_0.todas (comprobarLocal columnas lG78.k lG78.p) := by decide +kernel
private theorem lR78_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR78_0) := locales (lS78 z) lR78_0ok

private noncomputable def lG79 : Grupo := tomaGrupo% "datos/L17-79.serie"
private theorem lG79f0 : lG79.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG79f1 : buscar baseL lG79.b lG79.mascara lG79.t.a lG79.d.a lG79.a := by decide +kernel
private theorem lG79f2 : buscar baseL lG79.b lG79.mascara lG79.t.b lG79.d.b lG79.l := by decide +kernel
private theorem lG79f3 : buscar baseL lG79.b lG79.mascara lG79.t.c lG79.d.c lG79.c := by decide +kernel
private theorem lG79f4 : enlaza baseL lG79.t lG79.d 1 lG79.u := by decide +kernel
private theorem lG79f5 : enlaza baseL lG79.t lG79.d 2 lG79.v := by decide +kernel
private theorem lG79f6 : enlaza baseL lG79.t lG79.d 3 lG79.w := by decide +kernel
private theorem lG79f7 : exporta baseL lG79.k lG79.t lG79.p := by decide +kernel
private theorem sellolG79 : Certifica baseL lG79 :=
  ⟨lG79f0,lG79f1,lG79f2,lG79f3,lG79f4,lG79f5,lG79f6,lG79f7⟩
private theorem lS79 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG79.k lG79.p := sellolG79.ampliar (z.en (by decide +kernel))

private noncomputable def lR79_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-79-0.lc"
private theorem lR79_0ok : lR79_0.todas (comprobarLocal columnas lG79.k lG79.p) := by decide +kernel
private theorem lR79_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR79_0) := locales (lS79 z) lR79_0ok

private noncomputable def lG80 : Grupo := tomaGrupo% "datos/L17-80.serie"
private theorem lG80f0 : lG80.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG80f1 : buscar baseL lG80.b lG80.mascara lG80.t.a lG80.d.a lG80.a := by decide +kernel
private theorem lG80f2 : buscar baseL lG80.b lG80.mascara lG80.t.b lG80.d.b lG80.l := by decide +kernel
private theorem lG80f3 : buscar baseL lG80.b lG80.mascara lG80.t.c lG80.d.c lG80.c := by decide +kernel
private theorem lG80f4 : enlaza baseL lG80.t lG80.d 1 lG80.u := by decide +kernel
private theorem lG80f5 : enlaza baseL lG80.t lG80.d 2 lG80.v := by decide +kernel
private theorem lG80f6 : enlaza baseL lG80.t lG80.d 3 lG80.w := by decide +kernel
private theorem lG80f7 : exporta baseL lG80.k lG80.t lG80.p := by decide +kernel
private theorem sellolG80 : Certifica baseL lG80 :=
  ⟨lG80f0,lG80f1,lG80f2,lG80f3,lG80f4,lG80f5,lG80f6,lG80f7⟩
private theorem lS80 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG80.k lG80.p := sellolG80.ampliar (z.en (by decide +kernel))

private noncomputable def lR80_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-80-0.lc"
private theorem lR80_0ok : lR80_0.todas (comprobarLocal columnas lG80.k lG80.p) := by decide +kernel
private theorem lR80_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR80_0) := locales (lS80 z) lR80_0ok

private noncomputable def lG81 : Grupo := tomaGrupo% "datos/L17-81.serie"
private theorem lG81f0 : lG81.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG81f1 : buscar baseL lG81.b lG81.mascara lG81.t.a lG81.d.a lG81.a := by decide +kernel
private theorem lG81f2 : buscar baseL lG81.b lG81.mascara lG81.t.b lG81.d.b lG81.l := by decide +kernel
private theorem lG81f3 : buscar baseL lG81.b lG81.mascara lG81.t.c lG81.d.c lG81.c := by decide +kernel
private theorem lG81f4 : enlaza baseL lG81.t lG81.d 1 lG81.u := by decide +kernel
private theorem lG81f5 : enlaza baseL lG81.t lG81.d 2 lG81.v := by decide +kernel
private theorem lG81f6 : enlaza baseL lG81.t lG81.d 3 lG81.w := by decide +kernel
private theorem lG81f7 : exporta baseL lG81.k lG81.t lG81.p := by decide +kernel
private theorem sellolG81 : Certifica baseL lG81 :=
  ⟨lG81f0,lG81f1,lG81f2,lG81f3,lG81f4,lG81f5,lG81f6,lG81f7⟩
private theorem lS81 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG81.k lG81.p := sellolG81.ampliar (z.en (by decide +kernel))

private noncomputable def lR81_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-81-0.lc"
private theorem lR81_0ok : lR81_0.todas (comprobarLocal columnas lG81.k lG81.p) := by decide +kernel
private theorem lR81_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR81_0) := locales (lS81 z) lR81_0ok

private noncomputable def lG82 : Grupo := tomaGrupo% "datos/L17-82.serie"
private theorem lG82f0 : lG82.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG82f1 : buscar baseL lG82.b lG82.mascara lG82.t.a lG82.d.a lG82.a := by decide +kernel
private theorem lG82f2 : buscar baseL lG82.b lG82.mascara lG82.t.b lG82.d.b lG82.l := by decide +kernel
private theorem lG82f3 : buscar baseL lG82.b lG82.mascara lG82.t.c lG82.d.c lG82.c := by decide +kernel
private theorem lG82f4 : enlaza baseL lG82.t lG82.d 1 lG82.u := by decide +kernel
private theorem lG82f5 : enlaza baseL lG82.t lG82.d 2 lG82.v := by decide +kernel
private theorem lG82f6 : enlaza baseL lG82.t lG82.d 3 lG82.w := by decide +kernel
private theorem lG82f7 : exporta baseL lG82.k lG82.t lG82.p := by decide +kernel
private theorem sellolG82 : Certifica baseL lG82 :=
  ⟨lG82f0,lG82f1,lG82f2,lG82f3,lG82f4,lG82f5,lG82f6,lG82f7⟩
private theorem lS82 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG82.k lG82.p := sellolG82.ampliar (z.en (by decide +kernel))

private noncomputable def lR82_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-82-0.lc"
private theorem lR82_0ok : lR82_0.todas (comprobarLocal columnas lG82.k lG82.p) := by decide +kernel
private theorem lR82_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR82_0) := locales (lS82 z) lR82_0ok

private noncomputable def lG83 : Grupo := tomaGrupo% "datos/L17-83.serie"
private theorem lG83f0 : lG83.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG83f1 : buscar baseL lG83.b lG83.mascara lG83.t.a lG83.d.a lG83.a := by decide +kernel
private theorem lG83f2 : buscar baseL lG83.b lG83.mascara lG83.t.b lG83.d.b lG83.l := by decide +kernel
private theorem lG83f3 : buscar baseL lG83.b lG83.mascara lG83.t.c lG83.d.c lG83.c := by decide +kernel
private theorem lG83f4 : enlaza baseL lG83.t lG83.d 1 lG83.u := by decide +kernel
private theorem lG83f5 : enlaza baseL lG83.t lG83.d 2 lG83.v := by decide +kernel
private theorem lG83f6 : enlaza baseL lG83.t lG83.d 3 lG83.w := by decide +kernel
private theorem lG83f7 : exporta baseL lG83.k lG83.t lG83.p := by decide +kernel
private theorem sellolG83 : Certifica baseL lG83 :=
  ⟨lG83f0,lG83f1,lG83f2,lG83f3,lG83f4,lG83f5,lG83f6,lG83f7⟩
private theorem lS83 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG83.k lG83.p := sellolG83.ampliar (z.en (by decide +kernel))

private noncomputable def lR83_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-83-0.lc"
private theorem lR83_0ok : lR83_0.todas (comprobarLocal columnas lG83.k lG83.p) := by decide +kernel
private theorem lR83_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR83_0) := locales (lS83 z) lR83_0ok

private noncomputable def lG84 : Grupo := tomaGrupo% "datos/L17-84.serie"
private theorem lG84f0 : lG84.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG84f1 : buscar baseL lG84.b lG84.mascara lG84.t.a lG84.d.a lG84.a := by decide +kernel
private theorem lG84f2 : buscar baseL lG84.b lG84.mascara lG84.t.b lG84.d.b lG84.l := by decide +kernel
private theorem lG84f3 : buscar baseL lG84.b lG84.mascara lG84.t.c lG84.d.c lG84.c := by decide +kernel
private theorem lG84f4 : enlaza baseL lG84.t lG84.d 1 lG84.u := by decide +kernel
private theorem lG84f5 : enlaza baseL lG84.t lG84.d 2 lG84.v := by decide +kernel
private theorem lG84f6 : enlaza baseL lG84.t lG84.d 3 lG84.w := by decide +kernel
private theorem lG84f7 : exporta baseL lG84.k lG84.t lG84.p := by decide +kernel
private theorem sellolG84 : Certifica baseL lG84 :=
  ⟨lG84f0,lG84f1,lG84f2,lG84f3,lG84f4,lG84f5,lG84f6,lG84f7⟩
private theorem lS84 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG84.k lG84.p := sellolG84.ampliar (z.en (by decide +kernel))

private noncomputable def lR84_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-84-0.lc"
private theorem lR84_0ok : lR84_0.todas (comprobarLocal columnas lG84.k lG84.p) := by decide +kernel
private theorem lR84_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR84_0) := locales (lS84 z) lR84_0ok

private noncomputable def lG85 : Grupo := tomaGrupo% "datos/L17-85.serie"
private theorem lG85f0 : lG85.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG85f1 : buscar baseL lG85.b lG85.mascara lG85.t.a lG85.d.a lG85.a := by decide +kernel
private theorem lG85f2 : buscar baseL lG85.b lG85.mascara lG85.t.b lG85.d.b lG85.l := by decide +kernel
private theorem lG85f3 : buscar baseL lG85.b lG85.mascara lG85.t.c lG85.d.c lG85.c := by decide +kernel
private theorem lG85f4 : enlaza baseL lG85.t lG85.d 1 lG85.u := by decide +kernel
private theorem lG85f5 : enlaza baseL lG85.t lG85.d 2 lG85.v := by decide +kernel
private theorem lG85f6 : enlaza baseL lG85.t lG85.d 3 lG85.w := by decide +kernel
private theorem lG85f7 : exporta baseL lG85.k lG85.t lG85.p := by decide +kernel
private theorem sellolG85 : Certifica baseL lG85 :=
  ⟨lG85f0,lG85f1,lG85f2,lG85f3,lG85f4,lG85f5,lG85f6,lG85f7⟩
private theorem lS85 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG85.k lG85.p := sellolG85.ampliar (z.en (by decide +kernel))

private noncomputable def lR85_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-85-0.lc"
private theorem lR85_0ok : lR85_0.todas (comprobarLocal columnas lG85.k lG85.p) := by decide +kernel
private theorem lR85_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR85_0) := locales (lS85 z) lR85_0ok

private noncomputable def lG86 : Grupo := tomaGrupo% "datos/L17-86.serie"
private theorem lG86f0 : lG86.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG86f1 : buscar baseL lG86.b lG86.mascara lG86.t.a lG86.d.a lG86.a := by decide +kernel
private theorem lG86f2 : buscar baseL lG86.b lG86.mascara lG86.t.b lG86.d.b lG86.l := by decide +kernel
private theorem lG86f3 : buscar baseL lG86.b lG86.mascara lG86.t.c lG86.d.c lG86.c := by decide +kernel
private theorem lG86f4 : enlaza baseL lG86.t lG86.d 1 lG86.u := by decide +kernel
private theorem lG86f5 : enlaza baseL lG86.t lG86.d 2 lG86.v := by decide +kernel
private theorem lG86f6 : enlaza baseL lG86.t lG86.d 3 lG86.w := by decide +kernel
private theorem lG86f7 : exporta baseL lG86.k lG86.t lG86.p := by decide +kernel
private theorem sellolG86 : Certifica baseL lG86 :=
  ⟨lG86f0,lG86f1,lG86f2,lG86f3,lG86f4,lG86f5,lG86f6,lG86f7⟩
private theorem lS86 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG86.k lG86.p := sellolG86.ampliar (z.en (by decide +kernel))

private noncomputable def lR86_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-86-0.lc"
private theorem lR86_0ok : lR86_0.todas (comprobarLocal columnas lG86.k lG86.p) := by decide +kernel
private theorem lR86_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR86_0) := locales (lS86 z) lR86_0ok

private noncomputable def lG87 : Grupo := tomaGrupo% "datos/L17-87.serie"
private theorem lG87f0 : lG87.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG87f1 : buscar baseL lG87.b lG87.mascara lG87.t.a lG87.d.a lG87.a := by decide +kernel
private theorem lG87f2 : buscar baseL lG87.b lG87.mascara lG87.t.b lG87.d.b lG87.l := by decide +kernel
private theorem lG87f3 : buscar baseL lG87.b lG87.mascara lG87.t.c lG87.d.c lG87.c := by decide +kernel
private theorem lG87f4 : enlaza baseL lG87.t lG87.d 1 lG87.u := by decide +kernel
private theorem lG87f5 : enlaza baseL lG87.t lG87.d 2 lG87.v := by decide +kernel
private theorem lG87f6 : enlaza baseL lG87.t lG87.d 3 lG87.w := by decide +kernel
private theorem lG87f7 : exporta baseL lG87.k lG87.t lG87.p := by decide +kernel
private theorem sellolG87 : Certifica baseL lG87 :=
  ⟨lG87f0,lG87f1,lG87f2,lG87f3,lG87f4,lG87f5,lG87f6,lG87f7⟩
private theorem lS87 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG87.k lG87.p := sellolG87.ampliar (z.en (by decide +kernel))

private noncomputable def lR87_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-87-0.lc"
private theorem lR87_0ok : lR87_0.todas (comprobarLocal columnas lG87.k lG87.p) := by decide +kernel
private theorem lR87_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR87_0) := locales (lS87 z) lR87_0ok

private noncomputable def lG88 : Grupo := tomaGrupo% "datos/L17-88.serie"
private theorem lG88f0 : lG88.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG88f1 : buscar baseL lG88.b lG88.mascara lG88.t.a lG88.d.a lG88.a := by decide +kernel
private theorem lG88f2 : buscar baseL lG88.b lG88.mascara lG88.t.b lG88.d.b lG88.l := by decide +kernel
private theorem lG88f3 : buscar baseL lG88.b lG88.mascara lG88.t.c lG88.d.c lG88.c := by decide +kernel
private theorem lG88f4 : enlaza baseL lG88.t lG88.d 1 lG88.u := by decide +kernel
private theorem lG88f5 : enlaza baseL lG88.t lG88.d 2 lG88.v := by decide +kernel
private theorem lG88f6 : enlaza baseL lG88.t lG88.d 3 lG88.w := by decide +kernel
private theorem lG88f7 : exporta baseL lG88.k lG88.t lG88.p := by decide +kernel
private theorem sellolG88 : Certifica baseL lG88 :=
  ⟨lG88f0,lG88f1,lG88f2,lG88f3,lG88f4,lG88f5,lG88f6,lG88f7⟩
private theorem lS88 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG88.k lG88.p := sellolG88.ampliar (z.en (by decide +kernel))

private noncomputable def lR88_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-88-0.lc"
private theorem lR88_0ok : lR88_0.todas (comprobarLocal columnas lG88.k lG88.p) := by decide +kernel
private theorem lR88_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR88_0) := locales (lS88 z) lR88_0ok

private noncomputable def lG89 : Grupo := tomaGrupo% "datos/L17-89.serie"
private theorem lG89f0 : lG89.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG89f1 : buscar baseL lG89.b lG89.mascara lG89.t.a lG89.d.a lG89.a := by decide +kernel
private theorem lG89f2 : buscar baseL lG89.b lG89.mascara lG89.t.b lG89.d.b lG89.l := by decide +kernel
private theorem lG89f3 : buscar baseL lG89.b lG89.mascara lG89.t.c lG89.d.c lG89.c := by decide +kernel
private theorem lG89f4 : enlaza baseL lG89.t lG89.d 1 lG89.u := by decide +kernel
private theorem lG89f5 : enlaza baseL lG89.t lG89.d 2 lG89.v := by decide +kernel
private theorem lG89f6 : enlaza baseL lG89.t lG89.d 3 lG89.w := by decide +kernel
private theorem lG89f7 : exporta baseL lG89.k lG89.t lG89.p := by decide +kernel
private theorem sellolG89 : Certifica baseL lG89 :=
  ⟨lG89f0,lG89f1,lG89f2,lG89f3,lG89f4,lG89f5,lG89f6,lG89f7⟩
private theorem lS89 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG89.k lG89.p := sellolG89.ampliar (z.en (by decide +kernel))

private noncomputable def lR89_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-89-0.lc"
private theorem lR89_0ok : lR89_0.todas (comprobarLocal columnas lG89.k lG89.p) := by decide +kernel
private theorem lR89_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR89_0) := locales (lS89 z) lR89_0ok

private noncomputable def lG90 : Grupo := tomaGrupo% "datos/L17-90.serie"
private theorem lG90f0 : lG90.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG90f1 : buscar baseL lG90.b lG90.mascara lG90.t.a lG90.d.a lG90.a := by decide +kernel
private theorem lG90f2 : buscar baseL lG90.b lG90.mascara lG90.t.b lG90.d.b lG90.l := by decide +kernel
private theorem lG90f3 : buscar baseL lG90.b lG90.mascara lG90.t.c lG90.d.c lG90.c := by decide +kernel
private theorem lG90f4 : enlaza baseL lG90.t lG90.d 1 lG90.u := by decide +kernel
private theorem lG90f5 : enlaza baseL lG90.t lG90.d 2 lG90.v := by decide +kernel
private theorem lG90f6 : enlaza baseL lG90.t lG90.d 3 lG90.w := by decide +kernel
private theorem lG90f7 : exporta baseL lG90.k lG90.t lG90.p := by decide +kernel
private theorem sellolG90 : Certifica baseL lG90 :=
  ⟨lG90f0,lG90f1,lG90f2,lG90f3,lG90f4,lG90f5,lG90f6,lG90f7⟩
private theorem lS90 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG90.k lG90.p := sellolG90.ampliar (z.en (by decide +kernel))

private noncomputable def lR90_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-90-0.lc"
private theorem lR90_0ok : lR90_0.todas (comprobarLocal columnas lG90.k lG90.p) := by decide +kernel
private theorem lR90_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR90_0) := locales (lS90 z) lR90_0ok

private noncomputable def lG91 : Grupo := tomaGrupo% "datos/L17-91.serie"
private theorem lG91f0 : lG91.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG91f1 : buscar baseL lG91.b lG91.mascara lG91.t.a lG91.d.a lG91.a := by decide +kernel
private theorem lG91f2 : buscar baseL lG91.b lG91.mascara lG91.t.b lG91.d.b lG91.l := by decide +kernel
private theorem lG91f3 : buscar baseL lG91.b lG91.mascara lG91.t.c lG91.d.c lG91.c := by decide +kernel
private theorem lG91f4 : enlaza baseL lG91.t lG91.d 1 lG91.u := by decide +kernel
private theorem lG91f5 : enlaza baseL lG91.t lG91.d 2 lG91.v := by decide +kernel
private theorem lG91f6 : enlaza baseL lG91.t lG91.d 3 lG91.w := by decide +kernel
private theorem lG91f7 : exporta baseL lG91.k lG91.t lG91.p := by decide +kernel
private theorem sellolG91 : Certifica baseL lG91 :=
  ⟨lG91f0,lG91f1,lG91f2,lG91f3,lG91f4,lG91f5,lG91f6,lG91f7⟩
private theorem lS91 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG91.k lG91.p := sellolG91.ampliar (z.en (by decide +kernel))

private noncomputable def lR91_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-91-0.lc"
private theorem lR91_0ok : lR91_0.todas (comprobarLocal columnas lG91.k lG91.p) := by decide +kernel
private theorem lR91_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR91_0) := locales (lS91 z) lR91_0ok

private noncomputable def lG92 : Grupo := tomaGrupo% "datos/L17-92.serie"
private theorem lG92f0 : lG92.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG92f1 : buscar baseL lG92.b lG92.mascara lG92.t.a lG92.d.a lG92.a := by decide +kernel
private theorem lG92f2 : buscar baseL lG92.b lG92.mascara lG92.t.b lG92.d.b lG92.l := by decide +kernel
private theorem lG92f3 : buscar baseL lG92.b lG92.mascara lG92.t.c lG92.d.c lG92.c := by decide +kernel
private theorem lG92f4 : enlaza baseL lG92.t lG92.d 1 lG92.u := by decide +kernel
private theorem lG92f5 : enlaza baseL lG92.t lG92.d 2 lG92.v := by decide +kernel
private theorem lG92f6 : enlaza baseL lG92.t lG92.d 3 lG92.w := by decide +kernel
private theorem lG92f7 : exporta baseL lG92.k lG92.t lG92.p := by decide +kernel
private theorem sellolG92 : Certifica baseL lG92 :=
  ⟨lG92f0,lG92f1,lG92f2,lG92f3,lG92f4,lG92f5,lG92f6,lG92f7⟩
private theorem lS92 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG92.k lG92.p := sellolG92.ampliar (z.en (by decide +kernel))

private noncomputable def lR92_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-92-0.lc"
private theorem lR92_0ok : lR92_0.todas (comprobarLocal columnas lG92.k lG92.p) := by decide +kernel
private theorem lR92_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR92_0) := locales (lS92 z) lR92_0ok

private noncomputable def lG93 : Grupo := tomaGrupo% "datos/L17-93.serie"
private theorem lG93f0 : lG93.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG93f1 : buscar baseL lG93.b lG93.mascara lG93.t.a lG93.d.a lG93.a := by decide +kernel
private theorem lG93f2 : buscar baseL lG93.b lG93.mascara lG93.t.b lG93.d.b lG93.l := by decide +kernel
private theorem lG93f3 : buscar baseL lG93.b lG93.mascara lG93.t.c lG93.d.c lG93.c := by decide +kernel
private theorem lG93f4 : enlaza baseL lG93.t lG93.d 1 lG93.u := by decide +kernel
private theorem lG93f5 : enlaza baseL lG93.t lG93.d 2 lG93.v := by decide +kernel
private theorem lG93f6 : enlaza baseL lG93.t lG93.d 3 lG93.w := by decide +kernel
private theorem lG93f7 : exporta baseL lG93.k lG93.t lG93.p := by decide +kernel
private theorem sellolG93 : Certifica baseL lG93 :=
  ⟨lG93f0,lG93f1,lG93f2,lG93f3,lG93f4,lG93f5,lG93f6,lG93f7⟩
private theorem lS93 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG93.k lG93.p := sellolG93.ampliar (z.en (by decide +kernel))

private noncomputable def lR93_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-93-0.lc"
private theorem lR93_0ok : lR93_0.todas (comprobarLocal columnas lG93.k lG93.p) := by decide +kernel
private theorem lR93_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR93_0) := locales (lS93 z) lR93_0ok

private noncomputable def lG94 : Grupo := tomaGrupo% "datos/L17-94.serie"
private theorem lG94f0 : lG94.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG94f1 : buscar baseL lG94.b lG94.mascara lG94.t.a lG94.d.a lG94.a := by decide +kernel
private theorem lG94f2 : buscar baseL lG94.b lG94.mascara lG94.t.b lG94.d.b lG94.l := by decide +kernel
private theorem lG94f3 : buscar baseL lG94.b lG94.mascara lG94.t.c lG94.d.c lG94.c := by decide +kernel
private theorem lG94f4 : enlaza baseL lG94.t lG94.d 1 lG94.u := by decide +kernel
private theorem lG94f5 : enlaza baseL lG94.t lG94.d 2 lG94.v := by decide +kernel
private theorem lG94f6 : enlaza baseL lG94.t lG94.d 3 lG94.w := by decide +kernel
private theorem lG94f7 : exporta baseL lG94.k lG94.t lG94.p := by decide +kernel
private theorem sellolG94 : Certifica baseL lG94 :=
  ⟨lG94f0,lG94f1,lG94f2,lG94f3,lG94f4,lG94f5,lG94f6,lG94f7⟩
private theorem lS94 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG94.k lG94.p := sellolG94.ampliar (z.en (by decide +kernel))

private noncomputable def lR94_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-94-0.lc"
private theorem lR94_0ok : lR94_0.todas (comprobarLocal columnas lG94.k lG94.p) := by decide +kernel
private theorem lR94_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR94_0) := locales (lS94 z) lR94_0ok

private noncomputable def lG95 : Grupo := tomaGrupo% "datos/L17-95.serie"
private theorem lG95f0 : lG95.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG95f1 : buscar baseL lG95.b lG95.mascara lG95.t.a lG95.d.a lG95.a := by decide +kernel
private theorem lG95f2 : buscar baseL lG95.b lG95.mascara lG95.t.b lG95.d.b lG95.l := by decide +kernel
private theorem lG95f3 : buscar baseL lG95.b lG95.mascara lG95.t.c lG95.d.c lG95.c := by decide +kernel
private theorem lG95f4 : enlaza baseL lG95.t lG95.d 1 lG95.u := by decide +kernel
private theorem lG95f5 : enlaza baseL lG95.t lG95.d 2 lG95.v := by decide +kernel
private theorem lG95f6 : enlaza baseL lG95.t lG95.d 3 lG95.w := by decide +kernel
private theorem lG95f7 : exporta baseL lG95.k lG95.t lG95.p := by decide +kernel
private theorem sellolG95 : Certifica baseL lG95 :=
  ⟨lG95f0,lG95f1,lG95f2,lG95f3,lG95f4,lG95f5,lG95f6,lG95f7⟩
private theorem lS95 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG95.k lG95.p := sellolG95.ampliar (z.en (by decide +kernel))

private noncomputable def lR95_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-95-0.lc"
private theorem lR95_0ok : lR95_0.todas (comprobarLocal columnas lG95.k lG95.p) := by decide +kernel
private theorem lR95_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR95_0) := locales (lS95 z) lR95_0ok

private noncomputable def lG96 : Grupo := tomaGrupo% "datos/L17-96.serie"
private theorem lG96f0 : lG96.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG96f1 : buscar baseL lG96.b lG96.mascara lG96.t.a lG96.d.a lG96.a := by decide +kernel
private theorem lG96f2 : buscar baseL lG96.b lG96.mascara lG96.t.b lG96.d.b lG96.l := by decide +kernel
private theorem lG96f3 : buscar baseL lG96.b lG96.mascara lG96.t.c lG96.d.c lG96.c := by decide +kernel
private theorem lG96f4 : enlaza baseL lG96.t lG96.d 1 lG96.u := by decide +kernel
private theorem lG96f5 : enlaza baseL lG96.t lG96.d 2 lG96.v := by decide +kernel
private theorem lG96f6 : enlaza baseL lG96.t lG96.d 3 lG96.w := by decide +kernel
private theorem lG96f7 : exporta baseL lG96.k lG96.t lG96.p := by decide +kernel
private theorem sellolG96 : Certifica baseL lG96 :=
  ⟨lG96f0,lG96f1,lG96f2,lG96f3,lG96f4,lG96f5,lG96f6,lG96f7⟩
private theorem lS96 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG96.k lG96.p := sellolG96.ampliar (z.en (by decide +kernel))

private noncomputable def lR96_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-96-0.lc"
private theorem lR96_0ok : lR96_0.todas (comprobarLocal columnas lG96.k lG96.p) := by decide +kernel
private theorem lR96_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR96_0) := locales (lS96 z) lR96_0ok

private noncomputable def lG97 : Grupo := tomaGrupo% "datos/L17-97.serie"
private theorem lG97f0 : lG97.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG97f1 : buscar baseL lG97.b lG97.mascara lG97.t.a lG97.d.a lG97.a := by decide +kernel
private theorem lG97f2 : buscar baseL lG97.b lG97.mascara lG97.t.b lG97.d.b lG97.l := by decide +kernel
private theorem lG97f3 : buscar baseL lG97.b lG97.mascara lG97.t.c lG97.d.c lG97.c := by decide +kernel
private theorem lG97f4 : enlaza baseL lG97.t lG97.d 1 lG97.u := by decide +kernel
private theorem lG97f5 : enlaza baseL lG97.t lG97.d 2 lG97.v := by decide +kernel
private theorem lG97f6 : enlaza baseL lG97.t lG97.d 3 lG97.w := by decide +kernel
private theorem lG97f7 : exporta baseL lG97.k lG97.t lG97.p := by decide +kernel
private theorem sellolG97 : Certifica baseL lG97 :=
  ⟨lG97f0,lG97f1,lG97f2,lG97f3,lG97f4,lG97f5,lG97f6,lG97f7⟩
private theorem lS97 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG97.k lG97.p := sellolG97.ampliar (z.en (by decide +kernel))

private noncomputable def lR97_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-97-0.lc"
private theorem lR97_0ok : lR97_0.todas (comprobarLocal columnas lG97.k lG97.p) := by decide +kernel
private theorem lR97_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR97_0) := locales (lS97 z) lR97_0ok

private noncomputable def lG98 : Grupo := tomaGrupo% "datos/L17-98.serie"
private theorem lG98f0 : lG98.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG98f1 : buscar baseL lG98.b lG98.mascara lG98.t.a lG98.d.a lG98.a := by decide +kernel
private theorem lG98f2 : buscar baseL lG98.b lG98.mascara lG98.t.b lG98.d.b lG98.l := by decide +kernel
private theorem lG98f3 : buscar baseL lG98.b lG98.mascara lG98.t.c lG98.d.c lG98.c := by decide +kernel
private theorem lG98f4 : enlaza baseL lG98.t lG98.d 1 lG98.u := by decide +kernel
private theorem lG98f5 : enlaza baseL lG98.t lG98.d 2 lG98.v := by decide +kernel
private theorem lG98f6 : enlaza baseL lG98.t lG98.d 3 lG98.w := by decide +kernel
private theorem lG98f7 : exporta baseL lG98.k lG98.t lG98.p := by decide +kernel
private theorem sellolG98 : Certifica baseL lG98 :=
  ⟨lG98f0,lG98f1,lG98f2,lG98f3,lG98f4,lG98f5,lG98f6,lG98f7⟩
private theorem lS98 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG98.k lG98.p := sellolG98.ampliar (z.en (by decide +kernel))

private noncomputable def lR98_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-98-0.lc"
private theorem lR98_0ok : lR98_0.todas (comprobarLocal columnas lG98.k lG98.p) := by decide +kernel
private theorem lR98_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR98_0) := locales (lS98 z) lR98_0ok

private noncomputable def lG99 : Grupo := tomaGrupo% "datos/L17-99.serie"
private theorem lG99f0 : lG99.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG99f1 : buscar baseL lG99.b lG99.mascara lG99.t.a lG99.d.a lG99.a := by decide +kernel
private theorem lG99f2 : buscar baseL lG99.b lG99.mascara lG99.t.b lG99.d.b lG99.l := by decide +kernel
private theorem lG99f3 : buscar baseL lG99.b lG99.mascara lG99.t.c lG99.d.c lG99.c := by decide +kernel
private theorem lG99f4 : enlaza baseL lG99.t lG99.d 1 lG99.u := by decide +kernel
private theorem lG99f5 : enlaza baseL lG99.t lG99.d 2 lG99.v := by decide +kernel
private theorem lG99f6 : enlaza baseL lG99.t lG99.d 3 lG99.w := by decide +kernel
private theorem lG99f7 : exporta baseL lG99.k lG99.t lG99.p := by decide +kernel
private theorem sellolG99 : Certifica baseL lG99 :=
  ⟨lG99f0,lG99f1,lG99f2,lG99f3,lG99f4,lG99f5,lG99f6,lG99f7⟩
private theorem lS99 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG99.k lG99.p := sellolG99.ampliar (z.en (by decide +kernel))

private noncomputable def lR99_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-99-0.lc"
private theorem lR99_0ok : lR99_0.todas (comprobarLocal columnas lG99.k lG99.p) := by decide +kernel
private theorem lR99_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR99_0) := locales (lS99 z) lR99_0ok

private noncomputable def lG100 : Grupo := tomaGrupo% "datos/L17-100.serie"
private theorem lG100f0 : lG100.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG100f1 : buscar baseL lG100.b lG100.mascara lG100.t.a lG100.d.a lG100.a := by decide +kernel
private theorem lG100f2 : buscar baseL lG100.b lG100.mascara lG100.t.b lG100.d.b lG100.l := by decide +kernel
private theorem lG100f3 : buscar baseL lG100.b lG100.mascara lG100.t.c lG100.d.c lG100.c := by decide +kernel
private theorem lG100f4 : enlaza baseL lG100.t lG100.d 1 lG100.u := by decide +kernel
private theorem lG100f5 : enlaza baseL lG100.t lG100.d 2 lG100.v := by decide +kernel
private theorem lG100f6 : enlaza baseL lG100.t lG100.d 3 lG100.w := by decide +kernel
private theorem lG100f7 : exporta baseL lG100.k lG100.t lG100.p := by decide +kernel
private theorem sellolG100 : Certifica baseL lG100 :=
  ⟨lG100f0,lG100f1,lG100f2,lG100f3,lG100f4,lG100f5,lG100f6,lG100f7⟩
private theorem lS100 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG100.k lG100.p := sellolG100.ampliar (z.en (by decide +kernel))

private noncomputable def lR100_0 : Coleccion ReglaLocal := tomaTramo% "datos/L17-100-0.lc"
private theorem lR100_0ok : lR100_0.todas (comprobarLocal columnas lG100.k lG100.p) := by decide +kernel
private theorem lR100_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR100_0) := locales (lS100 z) lR100_0ok

noncomputable def bancoL : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR1_0) (Coleccion.rama (bancoLocal lR1_1) (bancoLocal lR2_0))) (Coleccion.rama (bancoLocal lR3_0) (Coleccion.rama (bancoLocal lR4_0) (bancoLocal lR5_0)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR6_0) (Coleccion.rama (bancoLocal lR7_0) (bancoLocal lR8_0))) (Coleccion.rama (bancoLocal lR9_0) (Coleccion.rama (bancoLocal lR10_0) (bancoLocal lR11_0))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR12_0) (Coleccion.rama (bancoLocal lR13_0) (bancoLocal lR14_0))) (Coleccion.rama (bancoLocal lR15_0) (Coleccion.rama (bancoLocal lR16_0) (bancoLocal lR17_0)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR18_0) (Coleccion.rama (bancoLocal lR19_0) (bancoLocal lR20_0))) (Coleccion.rama (Coleccion.rama (bancoLocal lR21_0) (bancoLocal lR22_0)) (Coleccion.rama (bancoLocal lR23_0) (bancoLocal lR24_0)))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR25_0) (Coleccion.rama (bancoLocal lR26_0) (bancoLocal lR27_0))) (Coleccion.rama (bancoLocal lR28_0) (Coleccion.rama (bancoLocal lR29_0) (bancoLocal lR30_0)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR31_0) (Coleccion.rama (bancoLocal lR32_0) (bancoLocal lR33_0))) (Coleccion.rama (bancoLocal lR34_0) (Coleccion.rama (bancoLocal lR35_0) (bancoLocal lR36_0))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR37_0) (Coleccion.rama (bancoLocal lR38_0) (bancoLocal lR39_0))) (Coleccion.rama (bancoLocal lR40_0) (Coleccion.rama (bancoLocal lR41_0) (bancoLocal lR42_0)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR43_0) (Coleccion.rama (bancoLocal lR44_0) (bancoLocal lR45_0))) (Coleccion.rama (Coleccion.rama (bancoLocal lR46_0) (bancoLocal lR47_0)) (Coleccion.rama (bancoLocal lR48_0) (bancoLocal lR49_0))))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR50_0) (Coleccion.rama (bancoLocal lR51_0) (bancoLocal lR52_0))) (Coleccion.rama (bancoLocal lR53_0) (Coleccion.rama (bancoLocal lR54_0) (bancoLocal lR55_0)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR56_0) (Coleccion.rama (bancoLocal lR57_0) (bancoLocal lR58_0))) (Coleccion.rama (bancoLocal lR59_0) (Coleccion.rama (bancoLocal lR60_0) (bancoLocal lR61_0))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR62_0) (Coleccion.rama (bancoLocal lR63_0) (bancoLocal lR64_0))) (Coleccion.rama (bancoLocal lR65_0) (Coleccion.rama (bancoLocal lR66_0) (bancoLocal lR67_0)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR68_0) (Coleccion.rama (bancoLocal lR69_0) (bancoLocal lR70_0))) (Coleccion.rama (Coleccion.rama (bancoLocal lR71_0) (bancoLocal lR72_0)) (Coleccion.rama (bancoLocal lR73_0) (bancoLocal lR74_0)))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR75_0) (Coleccion.rama (bancoLocal lR76_0) (bancoLocal lR77_0))) (Coleccion.rama (bancoLocal lR78_0) (Coleccion.rama (bancoLocal lR79_0) (bancoLocal lR80_0)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR81_0) (Coleccion.rama (bancoLocal lR82_0) (bancoLocal lR83_0))) (Coleccion.rama (Coleccion.rama (bancoLocal lR84_0) (bancoLocal lR85_0)) (Coleccion.rama (bancoLocal lR86_0) (bancoLocal lR87_0))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR88_0) (Coleccion.rama (bancoLocal lR89_0) (bancoLocal lR90_0))) (Coleccion.rama (bancoLocal lR91_0) (Coleccion.rama (bancoLocal lR92_0) (bancoLocal lR93_0)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR94_0) (Coleccion.rama (bancoLocal lR95_0) (bancoLocal lR96_0))) (Coleccion.rama (Coleccion.rama (bancoLocal lR97_0) (bancoLocal lR98_0)) (Coleccion.rama (bancoLocal lR99_0) (bancoLocal lR100_0))))))))

theorem acreditaL {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) bancoL :=
  (acreditar (acreditar (acreditar (acreditar (acreditar (acreditar (lR1_0ac z) (acreditar (lR1_1ac z) (lR2_0ac z))) (acreditar (lR3_0ac z) (acreditar (lR4_0ac z) (lR5_0ac z)))) (acreditar (acreditar (lR6_0ac z) (acreditar (lR7_0ac z) (lR8_0ac z))) (acreditar (lR9_0ac z) (acreditar (lR10_0ac z) (lR11_0ac z))))) (acreditar (acreditar (acreditar (lR12_0ac z) (acreditar (lR13_0ac z) (lR14_0ac z))) (acreditar (lR15_0ac z) (acreditar (lR16_0ac z) (lR17_0ac z)))) (acreditar (acreditar (lR18_0ac z) (acreditar (lR19_0ac z) (lR20_0ac z))) (acreditar (acreditar (lR21_0ac z) (lR22_0ac z)) (acreditar (lR23_0ac z) (lR24_0ac z)))))) (acreditar (acreditar (acreditar (acreditar (lR25_0ac z) (acreditar (lR26_0ac z) (lR27_0ac z))) (acreditar (lR28_0ac z) (acreditar (lR29_0ac z) (lR30_0ac z)))) (acreditar (acreditar (lR31_0ac z) (acreditar (lR32_0ac z) (lR33_0ac z))) (acreditar (lR34_0ac z) (acreditar (lR35_0ac z) (lR36_0ac z))))) (acreditar (acreditar (acreditar (lR37_0ac z) (acreditar (lR38_0ac z) (lR39_0ac z))) (acreditar (lR40_0ac z) (acreditar (lR41_0ac z) (lR42_0ac z)))) (acreditar (acreditar (lR43_0ac z) (acreditar (lR44_0ac z) (lR45_0ac z))) (acreditar (acreditar (lR46_0ac z) (lR47_0ac z)) (acreditar (lR48_0ac z) (lR49_0ac z))))))) (acreditar (acreditar (acreditar (acreditar (acreditar (lR50_0ac z) (acreditar (lR51_0ac z) (lR52_0ac z))) (acreditar (lR53_0ac z) (acreditar (lR54_0ac z) (lR55_0ac z)))) (acreditar (acreditar (lR56_0ac z) (acreditar (lR57_0ac z) (lR58_0ac z))) (acreditar (lR59_0ac z) (acreditar (lR60_0ac z) (lR61_0ac z))))) (acreditar (acreditar (acreditar (lR62_0ac z) (acreditar (lR63_0ac z) (lR64_0ac z))) (acreditar (lR65_0ac z) (acreditar (lR66_0ac z) (lR67_0ac z)))) (acreditar (acreditar (lR68_0ac z) (acreditar (lR69_0ac z) (lR70_0ac z))) (acreditar (acreditar (lR71_0ac z) (lR72_0ac z)) (acreditar (lR73_0ac z) (lR74_0ac z)))))) (acreditar (acreditar (acreditar (acreditar (lR75_0ac z) (acreditar (lR76_0ac z) (lR77_0ac z))) (acreditar (lR78_0ac z) (acreditar (lR79_0ac z) (lR80_0ac z)))) (acreditar (acreditar (lR81_0ac z) (acreditar (lR82_0ac z) (lR83_0ac z))) (acreditar (acreditar (lR84_0ac z) (lR85_0ac z)) (acreditar (lR86_0ac z) (lR87_0ac z))))) (acreditar (acreditar (acreditar (lR88_0ac z) (acreditar (lR89_0ac z) (lR90_0ac z))) (acreditar (lR91_0ac z) (acreditar (lR92_0ac z) (lR93_0ac z)))) (acreditar (acreditar (lR94_0ac z) (acreditar (lR95_0ac z) (lR96_0ac z))) (acreditar (acreditar (lR97_0ac z) (lR98_0ac z)) (acreditar (lR99_0ac z) (lR100_0ac z))))))))

#print axioms acreditaL

end Particion592.Nucleo.Caso17
