# COLLATZ-EMRİYE — 08-12-2026 ALPÖGE & ARİTMETİK GEOMETRİ KÖPRÜSÜ
- **Tarih:** 2026-12-08 / 2026-12-09
- **Durum:** AKTİF BİRİNCİL ÖNCELİK (İç Dinamik Çekirdeği)
- **Kaynak Koleksiyon:** 42 Dosyalık Lean 4 Aritmetik Geometri & Etkili Yükseklik Paketi (Alpöge çerçevesi)

## 1. Çekirdek Modül Eşleşmeleri (L6 Kapanış Eşiği İçin)
1. **EffectiveRidout & SzpiroConjecture → 2-Adik Kapanış Kapısı (L6-E1):**
   - $3^k - 2^m$ lineer logaritma ve $S$-birim denklemlerindeki etkili yükseklik sınırları (`SizeAtMost`, `iteratedTower`, `ack`), yüksek 2-adik değerlemeli ($v_2$) yörüngelerde katsayı patlamasını dışlar.
2. **SkolemPositivity & FourTermEquation → RPF Transfer & Enerji Monotonluğu (L6-E2 / Navier-Stokes Eşleşmesi):**
   - Doğrusal rekürans dizilerinin pozitifliği ve dört terimli Diophantine denklemlerin sonluluğu, Lyapunov / Navier-Stokes enerji fonksiyonunun sapma rejimlerini sonlu bir istisna kümesine hapseder.
3. **ZilberPinkHeights & OptimalHeights (`krullDimension = 0`) → AnglePath Spiral İzolasyonu (L6-E3):**
   - Sıfır boyutlu optimal kesişimlerin koordinat oranlarının sınırlı dereceli tam sayı polinomlarının kökü olması (`CutOutOverIntegers`), AnglePath spiral yörüngelerindeki periyodik/ray adaylarını sonlu cebirsel noktalara indirger.

## 2. Üretilen Lean 4 Köprü Dosyası
- `lean/CollatzConditionalBridges.lean` (Sıfır-float, `Computable₂` / `Statement : Prop` paketleme mimarisiyle uyumlu)
