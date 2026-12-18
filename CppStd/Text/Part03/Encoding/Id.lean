import CppStd.Text.Part03.Encoding.IdTable
/-!
# [text.encoding.id] Enumeration `text_encoding::id`

Generated from `source/text.tex`, [text.encoding.id]. The enumerator list is
the draft's, in its order.
-/

namespace CppStd.Text.Part03

-- The table of enumerators with their values is `idTable` in `CppStd.Text.Part03.Encoding.IdTable`.

/-- [text.encoding.id]: the enumeration `text_encoding::id`. -/
inductive Id where
  /-- `id::other` -/
  | other
  /-- `id::unknown` -/
  | unknown
  | ASCII
  | ISOLatin1
  | ISOLatin2
  | ISOLatin3
  | ISOLatin4
  | ISOLatinCyrillic
  | ISOLatinArabic
  | ISOLatinGreek
  | ISOLatinHebrew
  | ISOLatin5
  | ISOLatin6
  | ISOTextComm
  | HalfWidthKatakana
  | JISEncoding
  | ShiftJIS
  | EUCPkdFmtJapanese
  | EUCFixWidJapanese
  | ISO4UnitedKingdom
  | ISO11SwedishForNames
  | ISO15Italian
  | ISO17Spanish
  | ISO21German
  | ISO60DanishNorwegian
  | ISO69French
  | ISO10646UTF1
  | ISO646basic1983
  | INVARIANT
  | ISO2IntlRefVersion
  | NATSSEFI
  | NATSSEFIADD
  | ISO10Swedish
  | KSC56011987
  | ISO2022KR
  | EUCKR
  | ISO2022JP
  | ISO2022JP2
  | ISO13JISC6220jp
  | ISO14JISC6220ro
  | ISO16Portuguese
  | ISO18Greek7Old
  | ISO19LatinGreek
  | ISO25French
  | ISO27LatinGreek1
  | ISO5427Cyrillic
  | ISO42JISC62261978
  | ISO47BSViewdata
  | ISO49INIS
  | ISO50INIS8
  | ISO51INISCyrillic
  | ISO54271981
  | ISO5428Greek
  | ISO57GB1988
  | ISO58GB231280
  | ISO61Norwegian2
  | ISO70VideotexSupp1
  | ISO84Portuguese2
  | ISO85Spanish2
  | ISO86Hungarian
  | ISO87JISX0208
  | ISO88Greek7
  | ISO89ASMO449
  | ISO90
  | ISO91JISC62291984a
  | ISO92JISC62991984b
  | ISO93JIS62291984badd
  | ISO94JIS62291984hand
  | ISO95JIS62291984handadd
  | ISO96JISC62291984kana
  | ISO2033
  | ISO99NAPLPS
  | ISO102T617bit
  | ISO103T618bit
  | ISO111ECMACyrillic
  | ISO121Canadian1
  | ISO122Canadian2
  | ISO123CSAZ24341985gr
  | ISO88596E
  | ISO88596I
  | ISO128T101G2
  | ISO88598E
  | ISO88598I
  | ISO139CSN369103
  | ISO141JUSIB1002
  | ISO143IECP271
  | ISO146Serbian
  | ISO147Macedonian
  | ISO150
  | ISO151Cuba
  | ISO6937Add
  | ISO153GOST1976874
  | ISO8859Supp
  | ISO10367Box
  | ISO158Lap
  | ISO159JISX02121990
  | ISO646Danish
  | USDK
  | DKUS
  | KSC5636
  | Unicode11UTF7
  | ISO2022CN
  | ISO2022CNEXT
  | UTF8
  | ISO885913
  | ISO885914
  | ISO885915
  | ISO885916
  | GBK
  | GB18030
  | OSDEBCDICDF0415
  | OSDEBCDICDF03IRV
  | OSDEBCDICDF041
  | ISO115481
  | KZ1048
  | UCS2
  | UCS4
  | UnicodeASCII
  | UnicodeLatin1
  | UnicodeJapanese
  | UnicodeIBM1261
  | UnicodeIBM1268
  | UnicodeIBM1276
  | UnicodeIBM1264
  | UnicodeIBM1265
  | Unicode11
  | SCSU
  | UTF7
  | UTF16BE
  | UTF16LE
  | UTF16
  | CESU8
  | UTF32
  | UTF32BE
  | UTF32LE
  | BOCU1
  | UTF7IMAP
  | Windows30Latin1
  | Windows31Latin1
  | Windows31Latin2
  | Windows31Latin5
  | HPRoman8
  | AdobeStandardEncoding
  | VenturaUS
  | VenturaInternational
  | DECMCS
  | PC850Multilingual
  | PCp852
  | PC8CodePage437
  | PC8DanishNorwegian
  | PC862LatinHebrew
  | PC8Turkish
  | IBMSymbols
  | IBMThai
  | HPLegal
  | HPPiFont
  | HPMath8
  | HPPSMath
  | HPDesktop
  | VenturaMath
  | MicrosoftPublishing
  | Windows31J
  | GB2312
  | Big5
  | Macintosh
  | IBM037
  | IBM038
  | IBM273
  | IBM274
  | IBM275
  | IBM277
  | IBM278
  | IBM280
  | IBM281
  | IBM284
  | IBM285
  | IBM290
  | IBM297
  | IBM420
  | IBM423
  | IBM424
  | IBM500
  | IBM851
  | IBM855
  | IBM857
  | IBM860
  | IBM861
  | IBM863
  | IBM864
  | IBM865
  | IBM868
  | IBM869
  | IBM870
  | IBM871
  | IBM880
  | IBM891
  | IBM903
  | IBM904
  | IBM905
  | IBM918
  | IBM1026
  | IBMEBCDICATDE
  | EBCDICATDEA
  | EBCDICCAFR
  | EBCDICDKNO
  | EBCDICDKNOA
  | EBCDICFISE
  | EBCDICFISEA
  | EBCDICFR
  | EBCDICIT
  | EBCDICPT
  | EBCDICES
  | EBCDICESA
  | EBCDICESS
  | EBCDICUK
  | EBCDICUS
  | Unknown8BiT
  | Mnemonic
  | Mnem
  | VISCII
  | VIQR
  | KOI8R
  | HZGB2312
  | IBM866
  | PC775Baltic
  | KOI8U
  | IBM00858
  | IBM00924
  | IBM01140
  | IBM01141
  | IBM01142
  | IBM01143
  | IBM01144
  | IBM01145
  | IBM01146
  | IBM01147
  | IBM01148
  | IBM01149
  | Big5HKSCS
  | IBM1047
  | PTCP154
  | Amiga1251
  | KOI7switched
  | BRF
  | TSCII
  | CP51932
  | windows874
  | windows1250
  | windows1251
  | windows1252
  | windows1253
  | windows1254
  | windows1255
  | windows1256
  | windows1257
  | windows1258
  | TIS620
  | CP50220
  deriving Repr, DecidableEq, Inhabited

namespace Id

/-- The MIB value of an enumerator ([text.encoding.id]). -/
def toMIB : Id → Int
  | .other => 1
  | .unknown => 2
  | .ASCII => 3
  | .ISOLatin1 => 4
  | .ISOLatin2 => 5
  | .ISOLatin3 => 6
  | .ISOLatin4 => 7
  | .ISOLatinCyrillic => 8
  | .ISOLatinArabic => 9
  | .ISOLatinGreek => 10
  | .ISOLatinHebrew => 11
  | .ISOLatin5 => 12
  | .ISOLatin6 => 13
  | .ISOTextComm => 14
  | .HalfWidthKatakana => 15
  | .JISEncoding => 16
  | .ShiftJIS => 17
  | .EUCPkdFmtJapanese => 18
  | .EUCFixWidJapanese => 19
  | .ISO4UnitedKingdom => 20
  | .ISO11SwedishForNames => 21
  | .ISO15Italian => 22
  | .ISO17Spanish => 23
  | .ISO21German => 24
  | .ISO60DanishNorwegian => 25
  | .ISO69French => 26
  | .ISO10646UTF1 => 27
  | .ISO646basic1983 => 28
  | .INVARIANT => 29
  | .ISO2IntlRefVersion => 30
  | .NATSSEFI => 31
  | .NATSSEFIADD => 32
  | .ISO10Swedish => 35
  | .KSC56011987 => 36
  | .ISO2022KR => 37
  | .EUCKR => 38
  | .ISO2022JP => 39
  | .ISO2022JP2 => 40
  | .ISO13JISC6220jp => 41
  | .ISO14JISC6220ro => 42
  | .ISO16Portuguese => 43
  | .ISO18Greek7Old => 44
  | .ISO19LatinGreek => 45
  | .ISO25French => 46
  | .ISO27LatinGreek1 => 47
  | .ISO5427Cyrillic => 48
  | .ISO42JISC62261978 => 49
  | .ISO47BSViewdata => 50
  | .ISO49INIS => 51
  | .ISO50INIS8 => 52
  | .ISO51INISCyrillic => 53
  | .ISO54271981 => 54
  | .ISO5428Greek => 55
  | .ISO57GB1988 => 56
  | .ISO58GB231280 => 57
  | .ISO61Norwegian2 => 58
  | .ISO70VideotexSupp1 => 59
  | .ISO84Portuguese2 => 60
  | .ISO85Spanish2 => 61
  | .ISO86Hungarian => 62
  | .ISO87JISX0208 => 63
  | .ISO88Greek7 => 64
  | .ISO89ASMO449 => 65
  | .ISO90 => 66
  | .ISO91JISC62291984a => 67
  | .ISO92JISC62991984b => 68
  | .ISO93JIS62291984badd => 69
  | .ISO94JIS62291984hand => 70
  | .ISO95JIS62291984handadd => 71
  | .ISO96JISC62291984kana => 72
  | .ISO2033 => 73
  | .ISO99NAPLPS => 74
  | .ISO102T617bit => 75
  | .ISO103T618bit => 76
  | .ISO111ECMACyrillic => 77
  | .ISO121Canadian1 => 78
  | .ISO122Canadian2 => 79
  | .ISO123CSAZ24341985gr => 80
  | .ISO88596E => 81
  | .ISO88596I => 82
  | .ISO128T101G2 => 83
  | .ISO88598E => 84
  | .ISO88598I => 85
  | .ISO139CSN369103 => 86
  | .ISO141JUSIB1002 => 87
  | .ISO143IECP271 => 88
  | .ISO146Serbian => 89
  | .ISO147Macedonian => 90
  | .ISO150 => 91
  | .ISO151Cuba => 92
  | .ISO6937Add => 93
  | .ISO153GOST1976874 => 94
  | .ISO8859Supp => 95
  | .ISO10367Box => 96
  | .ISO158Lap => 97
  | .ISO159JISX02121990 => 98
  | .ISO646Danish => 99
  | .USDK => 100
  | .DKUS => 101
  | .KSC5636 => 102
  | .Unicode11UTF7 => 103
  | .ISO2022CN => 104
  | .ISO2022CNEXT => 105
  | .UTF8 => 106
  | .ISO885913 => 109
  | .ISO885914 => 110
  | .ISO885915 => 111
  | .ISO885916 => 112
  | .GBK => 113
  | .GB18030 => 114
  | .OSDEBCDICDF0415 => 115
  | .OSDEBCDICDF03IRV => 116
  | .OSDEBCDICDF041 => 117
  | .ISO115481 => 118
  | .KZ1048 => 119
  | .UCS2 => 1000
  | .UCS4 => 1001
  | .UnicodeASCII => 1002
  | .UnicodeLatin1 => 1003
  | .UnicodeJapanese => 1004
  | .UnicodeIBM1261 => 1005
  | .UnicodeIBM1268 => 1006
  | .UnicodeIBM1276 => 1007
  | .UnicodeIBM1264 => 1008
  | .UnicodeIBM1265 => 1009
  | .Unicode11 => 1010
  | .SCSU => 1011
  | .UTF7 => 1012
  | .UTF16BE => 1013
  | .UTF16LE => 1014
  | .UTF16 => 1015
  | .CESU8 => 1016
  | .UTF32 => 1017
  | .UTF32BE => 1018
  | .UTF32LE => 1019
  | .BOCU1 => 1020
  | .UTF7IMAP => 1021
  | .Windows30Latin1 => 2000
  | .Windows31Latin1 => 2001
  | .Windows31Latin2 => 2002
  | .Windows31Latin5 => 2003
  | .HPRoman8 => 2004
  | .AdobeStandardEncoding => 2005
  | .VenturaUS => 2006
  | .VenturaInternational => 2007
  | .DECMCS => 2008
  | .PC850Multilingual => 2009
  | .PCp852 => 2010
  | .PC8CodePage437 => 2011
  | .PC8DanishNorwegian => 2012
  | .PC862LatinHebrew => 2013
  | .PC8Turkish => 2014
  | .IBMSymbols => 2015
  | .IBMThai => 2016
  | .HPLegal => 2017
  | .HPPiFont => 2018
  | .HPMath8 => 2019
  | .HPPSMath => 2020
  | .HPDesktop => 2021
  | .VenturaMath => 2022
  | .MicrosoftPublishing => 2023
  | .Windows31J => 2024
  | .GB2312 => 2025
  | .Big5 => 2026
  | .Macintosh => 2027
  | .IBM037 => 2028
  | .IBM038 => 2029
  | .IBM273 => 2030
  | .IBM274 => 2031
  | .IBM275 => 2032
  | .IBM277 => 2033
  | .IBM278 => 2034
  | .IBM280 => 2035
  | .IBM281 => 2036
  | .IBM284 => 2037
  | .IBM285 => 2038
  | .IBM290 => 2039
  | .IBM297 => 2040
  | .IBM420 => 2041
  | .IBM423 => 2042
  | .IBM424 => 2043
  | .IBM500 => 2044
  | .IBM851 => 2045
  | .IBM855 => 2046
  | .IBM857 => 2047
  | .IBM860 => 2048
  | .IBM861 => 2049
  | .IBM863 => 2050
  | .IBM864 => 2051
  | .IBM865 => 2052
  | .IBM868 => 2053
  | .IBM869 => 2054
  | .IBM870 => 2055
  | .IBM871 => 2056
  | .IBM880 => 2057
  | .IBM891 => 2058
  | .IBM903 => 2059
  | .IBM904 => 2060
  | .IBM905 => 2061
  | .IBM918 => 2062
  | .IBM1026 => 2063
  | .IBMEBCDICATDE => 2064
  | .EBCDICATDEA => 2065
  | .EBCDICCAFR => 2066
  | .EBCDICDKNO => 2067
  | .EBCDICDKNOA => 2068
  | .EBCDICFISE => 2069
  | .EBCDICFISEA => 2070
  | .EBCDICFR => 2071
  | .EBCDICIT => 2072
  | .EBCDICPT => 2073
  | .EBCDICES => 2074
  | .EBCDICESA => 2075
  | .EBCDICESS => 2076
  | .EBCDICUK => 2077
  | .EBCDICUS => 2078
  | .Unknown8BiT => 2079
  | .Mnemonic => 2080
  | .Mnem => 2081
  | .VISCII => 2082
  | .VIQR => 2083
  | .KOI8R => 2084
  | .HZGB2312 => 2085
  | .IBM866 => 2086
  | .PC775Baltic => 2087
  | .KOI8U => 2088
  | .IBM00858 => 2089
  | .IBM00924 => 2090
  | .IBM01140 => 2091
  | .IBM01141 => 2092
  | .IBM01142 => 2093
  | .IBM01143 => 2094
  | .IBM01144 => 2095
  | .IBM01145 => 2096
  | .IBM01146 => 2097
  | .IBM01147 => 2098
  | .IBM01148 => 2099
  | .IBM01149 => 2100
  | .Big5HKSCS => 2101
  | .IBM1047 => 2102
  | .PTCP154 => 2103
  | .Amiga1251 => 2104
  | .KOI7switched => 2105
  | .BRF => 2106
  | .TSCII => 2107
  | .CP51932 => 2108
  | .windows874 => 2109
  | .windows1250 => 2250
  | .windows1251 => 2251
  | .windows1252 => 2252
  | .windows1253 => 2253
  | .windows1254 => 2254
  | .windows1255 => 2255
  | .windows1256 => 2256
  | .windows1257 => 2257
  | .windows1258 => 2258
  | .TIS620 => 2259
  | .CP50220 => 2260

/-- The enumerator with a given MIB value, if any. -/
def ofMIB : Int → Option Id
  | 1 => some .other
  | 2 => some .unknown
  | 3 => some .ASCII
  | 4 => some .ISOLatin1
  | 5 => some .ISOLatin2
  | 6 => some .ISOLatin3
  | 7 => some .ISOLatin4
  | 8 => some .ISOLatinCyrillic
  | 9 => some .ISOLatinArabic
  | 10 => some .ISOLatinGreek
  | 11 => some .ISOLatinHebrew
  | 12 => some .ISOLatin5
  | 13 => some .ISOLatin6
  | 14 => some .ISOTextComm
  | 15 => some .HalfWidthKatakana
  | 16 => some .JISEncoding
  | 17 => some .ShiftJIS
  | 18 => some .EUCPkdFmtJapanese
  | 19 => some .EUCFixWidJapanese
  | 20 => some .ISO4UnitedKingdom
  | 21 => some .ISO11SwedishForNames
  | 22 => some .ISO15Italian
  | 23 => some .ISO17Spanish
  | 24 => some .ISO21German
  | 25 => some .ISO60DanishNorwegian
  | 26 => some .ISO69French
  | 27 => some .ISO10646UTF1
  | 28 => some .ISO646basic1983
  | 29 => some .INVARIANT
  | 30 => some .ISO2IntlRefVersion
  | 31 => some .NATSSEFI
  | 32 => some .NATSSEFIADD
  | 35 => some .ISO10Swedish
  | 36 => some .KSC56011987
  | 37 => some .ISO2022KR
  | 38 => some .EUCKR
  | 39 => some .ISO2022JP
  | 40 => some .ISO2022JP2
  | 41 => some .ISO13JISC6220jp
  | 42 => some .ISO14JISC6220ro
  | 43 => some .ISO16Portuguese
  | 44 => some .ISO18Greek7Old
  | 45 => some .ISO19LatinGreek
  | 46 => some .ISO25French
  | 47 => some .ISO27LatinGreek1
  | 48 => some .ISO5427Cyrillic
  | 49 => some .ISO42JISC62261978
  | 50 => some .ISO47BSViewdata
  | 51 => some .ISO49INIS
  | 52 => some .ISO50INIS8
  | 53 => some .ISO51INISCyrillic
  | 54 => some .ISO54271981
  | 55 => some .ISO5428Greek
  | 56 => some .ISO57GB1988
  | 57 => some .ISO58GB231280
  | 58 => some .ISO61Norwegian2
  | 59 => some .ISO70VideotexSupp1
  | 60 => some .ISO84Portuguese2
  | 61 => some .ISO85Spanish2
  | 62 => some .ISO86Hungarian
  | 63 => some .ISO87JISX0208
  | 64 => some .ISO88Greek7
  | 65 => some .ISO89ASMO449
  | 66 => some .ISO90
  | 67 => some .ISO91JISC62291984a
  | 68 => some .ISO92JISC62991984b
  | 69 => some .ISO93JIS62291984badd
  | 70 => some .ISO94JIS62291984hand
  | 71 => some .ISO95JIS62291984handadd
  | 72 => some .ISO96JISC62291984kana
  | 73 => some .ISO2033
  | 74 => some .ISO99NAPLPS
  | 75 => some .ISO102T617bit
  | 76 => some .ISO103T618bit
  | 77 => some .ISO111ECMACyrillic
  | 78 => some .ISO121Canadian1
  | 79 => some .ISO122Canadian2
  | 80 => some .ISO123CSAZ24341985gr
  | 81 => some .ISO88596E
  | 82 => some .ISO88596I
  | 83 => some .ISO128T101G2
  | 84 => some .ISO88598E
  | 85 => some .ISO88598I
  | 86 => some .ISO139CSN369103
  | 87 => some .ISO141JUSIB1002
  | 88 => some .ISO143IECP271
  | 89 => some .ISO146Serbian
  | 90 => some .ISO147Macedonian
  | 91 => some .ISO150
  | 92 => some .ISO151Cuba
  | 93 => some .ISO6937Add
  | 94 => some .ISO153GOST1976874
  | 95 => some .ISO8859Supp
  | 96 => some .ISO10367Box
  | 97 => some .ISO158Lap
  | 98 => some .ISO159JISX02121990
  | 99 => some .ISO646Danish
  | 100 => some .USDK
  | 101 => some .DKUS
  | 102 => some .KSC5636
  | 103 => some .Unicode11UTF7
  | 104 => some .ISO2022CN
  | 105 => some .ISO2022CNEXT
  | 106 => some .UTF8
  | 109 => some .ISO885913
  | 110 => some .ISO885914
  | 111 => some .ISO885915
  | 112 => some .ISO885916
  | 113 => some .GBK
  | 114 => some .GB18030
  | 115 => some .OSDEBCDICDF0415
  | 116 => some .OSDEBCDICDF03IRV
  | 117 => some .OSDEBCDICDF041
  | 118 => some .ISO115481
  | 119 => some .KZ1048
  | 1000 => some .UCS2
  | 1001 => some .UCS4
  | 1002 => some .UnicodeASCII
  | 1003 => some .UnicodeLatin1
  | 1004 => some .UnicodeJapanese
  | 1005 => some .UnicodeIBM1261
  | 1006 => some .UnicodeIBM1268
  | 1007 => some .UnicodeIBM1276
  | 1008 => some .UnicodeIBM1264
  | 1009 => some .UnicodeIBM1265
  | 1010 => some .Unicode11
  | 1011 => some .SCSU
  | 1012 => some .UTF7
  | 1013 => some .UTF16BE
  | 1014 => some .UTF16LE
  | 1015 => some .UTF16
  | 1016 => some .CESU8
  | 1017 => some .UTF32
  | 1018 => some .UTF32BE
  | 1019 => some .UTF32LE
  | 1020 => some .BOCU1
  | 1021 => some .UTF7IMAP
  | 2000 => some .Windows30Latin1
  | 2001 => some .Windows31Latin1
  | 2002 => some .Windows31Latin2
  | 2003 => some .Windows31Latin5
  | 2004 => some .HPRoman8
  | 2005 => some .AdobeStandardEncoding
  | 2006 => some .VenturaUS
  | 2007 => some .VenturaInternational
  | 2008 => some .DECMCS
  | 2009 => some .PC850Multilingual
  | 2010 => some .PCp852
  | 2011 => some .PC8CodePage437
  | 2012 => some .PC8DanishNorwegian
  | 2013 => some .PC862LatinHebrew
  | 2014 => some .PC8Turkish
  | 2015 => some .IBMSymbols
  | 2016 => some .IBMThai
  | 2017 => some .HPLegal
  | 2018 => some .HPPiFont
  | 2019 => some .HPMath8
  | 2020 => some .HPPSMath
  | 2021 => some .HPDesktop
  | 2022 => some .VenturaMath
  | 2023 => some .MicrosoftPublishing
  | 2024 => some .Windows31J
  | 2025 => some .GB2312
  | 2026 => some .Big5
  | 2027 => some .Macintosh
  | 2028 => some .IBM037
  | 2029 => some .IBM038
  | 2030 => some .IBM273
  | 2031 => some .IBM274
  | 2032 => some .IBM275
  | 2033 => some .IBM277
  | 2034 => some .IBM278
  | 2035 => some .IBM280
  | 2036 => some .IBM281
  | 2037 => some .IBM284
  | 2038 => some .IBM285
  | 2039 => some .IBM290
  | 2040 => some .IBM297
  | 2041 => some .IBM420
  | 2042 => some .IBM423
  | 2043 => some .IBM424
  | 2044 => some .IBM500
  | 2045 => some .IBM851
  | 2046 => some .IBM855
  | 2047 => some .IBM857
  | 2048 => some .IBM860
  | 2049 => some .IBM861
  | 2050 => some .IBM863
  | 2051 => some .IBM864
  | 2052 => some .IBM865
  | 2053 => some .IBM868
  | 2054 => some .IBM869
  | 2055 => some .IBM870
  | 2056 => some .IBM871
  | 2057 => some .IBM880
  | 2058 => some .IBM891
  | 2059 => some .IBM903
  | 2060 => some .IBM904
  | 2061 => some .IBM905
  | 2062 => some .IBM918
  | 2063 => some .IBM1026
  | 2064 => some .IBMEBCDICATDE
  | 2065 => some .EBCDICATDEA
  | 2066 => some .EBCDICCAFR
  | 2067 => some .EBCDICDKNO
  | 2068 => some .EBCDICDKNOA
  | 2069 => some .EBCDICFISE
  | 2070 => some .EBCDICFISEA
  | 2071 => some .EBCDICFR
  | 2072 => some .EBCDICIT
  | 2073 => some .EBCDICPT
  | 2074 => some .EBCDICES
  | 2075 => some .EBCDICESA
  | 2076 => some .EBCDICESS
  | 2077 => some .EBCDICUK
  | 2078 => some .EBCDICUS
  | 2079 => some .Unknown8BiT
  | 2080 => some .Mnemonic
  | 2081 => some .Mnem
  | 2082 => some .VISCII
  | 2083 => some .VIQR
  | 2084 => some .KOI8R
  | 2085 => some .HZGB2312
  | 2086 => some .IBM866
  | 2087 => some .PC775Baltic
  | 2088 => some .KOI8U
  | 2089 => some .IBM00858
  | 2090 => some .IBM00924
  | 2091 => some .IBM01140
  | 2092 => some .IBM01141
  | 2093 => some .IBM01142
  | 2094 => some .IBM01143
  | 2095 => some .IBM01144
  | 2096 => some .IBM01145
  | 2097 => some .IBM01146
  | 2098 => some .IBM01147
  | 2099 => some .IBM01148
  | 2100 => some .IBM01149
  | 2101 => some .Big5HKSCS
  | 2102 => some .IBM1047
  | 2103 => some .PTCP154
  | 2104 => some .Amiga1251
  | 2105 => some .KOI7switched
  | 2106 => some .BRF
  | 2107 => some .TSCII
  | 2108 => some .CP51932
  | 2109 => some .windows874
  | 2250 => some .windows1250
  | 2251 => some .windows1251
  | 2252 => some .windows1252
  | 2253 => some .windows1253
  | 2254 => some .windows1254
  | 2255 => some .windows1255
  | 2256 => some .windows1256
  | 2257 => some .windows1257
  | 2258 => some .windows1258
  | 2259 => some .TIS620
  | 2260 => some .CP50220
  | _ => none

theorem ofMIB_toMIB (a : Id) : ofMIB (toMIB a) = some a := by
  cases a <;> rfl

/-- Distinct enumerators have distinct MIB values. -/
theorem toMIB_injective {a b : Id} (h : toMIB a = toMIB b) : a = b := by
  have h' : ofMIB (toMIB a) = ofMIB (toMIB b) := by rw [h]
  rw [ofMIB_toMIB a, ofMIB_toMIB b] at h'
  exact Option.some.inj h'

theorem toMIB_ofMIB_eq_none {n : Int} (h : ofMIB n = none) : ∀ a, toMIB a ≠ n := by
  intro a e
  rw [← e, ofMIB_toMIB] at h
  cases h

/-- The enumerator spelling of `id::X`. -/
def nameOf : Id → String
  | .other => "other"
  | .unknown => "unknown"
  | .ASCII => "ASCII"
  | .ISOLatin1 => "ISOLatin1"
  | .ISOLatin2 => "ISOLatin2"
  | .ISOLatin3 => "ISOLatin3"
  | .ISOLatin4 => "ISOLatin4"
  | .ISOLatinCyrillic => "ISOLatinCyrillic"
  | .ISOLatinArabic => "ISOLatinArabic"
  | .ISOLatinGreek => "ISOLatinGreek"
  | .ISOLatinHebrew => "ISOLatinHebrew"
  | .ISOLatin5 => "ISOLatin5"
  | .ISOLatin6 => "ISOLatin6"
  | .ISOTextComm => "ISOTextComm"
  | .HalfWidthKatakana => "HalfWidthKatakana"
  | .JISEncoding => "JISEncoding"
  | .ShiftJIS => "ShiftJIS"
  | .EUCPkdFmtJapanese => "EUCPkdFmtJapanese"
  | .EUCFixWidJapanese => "EUCFixWidJapanese"
  | .ISO4UnitedKingdom => "ISO4UnitedKingdom"
  | .ISO11SwedishForNames => "ISO11SwedishForNames"
  | .ISO15Italian => "ISO15Italian"
  | .ISO17Spanish => "ISO17Spanish"
  | .ISO21German => "ISO21German"
  | .ISO60DanishNorwegian => "ISO60DanishNorwegian"
  | .ISO69French => "ISO69French"
  | .ISO10646UTF1 => "ISO10646UTF1"
  | .ISO646basic1983 => "ISO646basic1983"
  | .INVARIANT => "INVARIANT"
  | .ISO2IntlRefVersion => "ISO2IntlRefVersion"
  | .NATSSEFI => "NATSSEFI"
  | .NATSSEFIADD => "NATSSEFIADD"
  | .ISO10Swedish => "ISO10Swedish"
  | .KSC56011987 => "KSC56011987"
  | .ISO2022KR => "ISO2022KR"
  | .EUCKR => "EUCKR"
  | .ISO2022JP => "ISO2022JP"
  | .ISO2022JP2 => "ISO2022JP2"
  | .ISO13JISC6220jp => "ISO13JISC6220jp"
  | .ISO14JISC6220ro => "ISO14JISC6220ro"
  | .ISO16Portuguese => "ISO16Portuguese"
  | .ISO18Greek7Old => "ISO18Greek7Old"
  | .ISO19LatinGreek => "ISO19LatinGreek"
  | .ISO25French => "ISO25French"
  | .ISO27LatinGreek1 => "ISO27LatinGreek1"
  | .ISO5427Cyrillic => "ISO5427Cyrillic"
  | .ISO42JISC62261978 => "ISO42JISC62261978"
  | .ISO47BSViewdata => "ISO47BSViewdata"
  | .ISO49INIS => "ISO49INIS"
  | .ISO50INIS8 => "ISO50INIS8"
  | .ISO51INISCyrillic => "ISO51INISCyrillic"
  | .ISO54271981 => "ISO54271981"
  | .ISO5428Greek => "ISO5428Greek"
  | .ISO57GB1988 => "ISO57GB1988"
  | .ISO58GB231280 => "ISO58GB231280"
  | .ISO61Norwegian2 => "ISO61Norwegian2"
  | .ISO70VideotexSupp1 => "ISO70VideotexSupp1"
  | .ISO84Portuguese2 => "ISO84Portuguese2"
  | .ISO85Spanish2 => "ISO85Spanish2"
  | .ISO86Hungarian => "ISO86Hungarian"
  | .ISO87JISX0208 => "ISO87JISX0208"
  | .ISO88Greek7 => "ISO88Greek7"
  | .ISO89ASMO449 => "ISO89ASMO449"
  | .ISO90 => "ISO90"
  | .ISO91JISC62291984a => "ISO91JISC62291984a"
  | .ISO92JISC62991984b => "ISO92JISC62991984b"
  | .ISO93JIS62291984badd => "ISO93JIS62291984badd"
  | .ISO94JIS62291984hand => "ISO94JIS62291984hand"
  | .ISO95JIS62291984handadd => "ISO95JIS62291984handadd"
  | .ISO96JISC62291984kana => "ISO96JISC62291984kana"
  | .ISO2033 => "ISO2033"
  | .ISO99NAPLPS => "ISO99NAPLPS"
  | .ISO102T617bit => "ISO102T617bit"
  | .ISO103T618bit => "ISO103T618bit"
  | .ISO111ECMACyrillic => "ISO111ECMACyrillic"
  | .ISO121Canadian1 => "ISO121Canadian1"
  | .ISO122Canadian2 => "ISO122Canadian2"
  | .ISO123CSAZ24341985gr => "ISO123CSAZ24341985gr"
  | .ISO88596E => "ISO88596E"
  | .ISO88596I => "ISO88596I"
  | .ISO128T101G2 => "ISO128T101G2"
  | .ISO88598E => "ISO88598E"
  | .ISO88598I => "ISO88598I"
  | .ISO139CSN369103 => "ISO139CSN369103"
  | .ISO141JUSIB1002 => "ISO141JUSIB1002"
  | .ISO143IECP271 => "ISO143IECP271"
  | .ISO146Serbian => "ISO146Serbian"
  | .ISO147Macedonian => "ISO147Macedonian"
  | .ISO150 => "ISO150"
  | .ISO151Cuba => "ISO151Cuba"
  | .ISO6937Add => "ISO6937Add"
  | .ISO153GOST1976874 => "ISO153GOST1976874"
  | .ISO8859Supp => "ISO8859Supp"
  | .ISO10367Box => "ISO10367Box"
  | .ISO158Lap => "ISO158Lap"
  | .ISO159JISX02121990 => "ISO159JISX02121990"
  | .ISO646Danish => "ISO646Danish"
  | .USDK => "USDK"
  | .DKUS => "DKUS"
  | .KSC5636 => "KSC5636"
  | .Unicode11UTF7 => "Unicode11UTF7"
  | .ISO2022CN => "ISO2022CN"
  | .ISO2022CNEXT => "ISO2022CNEXT"
  | .UTF8 => "UTF8"
  | .ISO885913 => "ISO885913"
  | .ISO885914 => "ISO885914"
  | .ISO885915 => "ISO885915"
  | .ISO885916 => "ISO885916"
  | .GBK => "GBK"
  | .GB18030 => "GB18030"
  | .OSDEBCDICDF0415 => "OSDEBCDICDF0415"
  | .OSDEBCDICDF03IRV => "OSDEBCDICDF03IRV"
  | .OSDEBCDICDF041 => "OSDEBCDICDF041"
  | .ISO115481 => "ISO115481"
  | .KZ1048 => "KZ1048"
  | .UCS2 => "UCS2"
  | .UCS4 => "UCS4"
  | .UnicodeASCII => "UnicodeASCII"
  | .UnicodeLatin1 => "UnicodeLatin1"
  | .UnicodeJapanese => "UnicodeJapanese"
  | .UnicodeIBM1261 => "UnicodeIBM1261"
  | .UnicodeIBM1268 => "UnicodeIBM1268"
  | .UnicodeIBM1276 => "UnicodeIBM1276"
  | .UnicodeIBM1264 => "UnicodeIBM1264"
  | .UnicodeIBM1265 => "UnicodeIBM1265"
  | .Unicode11 => "Unicode11"
  | .SCSU => "SCSU"
  | .UTF7 => "UTF7"
  | .UTF16BE => "UTF16BE"
  | .UTF16LE => "UTF16LE"
  | .UTF16 => "UTF16"
  | .CESU8 => "CESU8"
  | .UTF32 => "UTF32"
  | .UTF32BE => "UTF32BE"
  | .UTF32LE => "UTF32LE"
  | .BOCU1 => "BOCU1"
  | .UTF7IMAP => "UTF7IMAP"
  | .Windows30Latin1 => "Windows30Latin1"
  | .Windows31Latin1 => "Windows31Latin1"
  | .Windows31Latin2 => "Windows31Latin2"
  | .Windows31Latin5 => "Windows31Latin5"
  | .HPRoman8 => "HPRoman8"
  | .AdobeStandardEncoding => "AdobeStandardEncoding"
  | .VenturaUS => "VenturaUS"
  | .VenturaInternational => "VenturaInternational"
  | .DECMCS => "DECMCS"
  | .PC850Multilingual => "PC850Multilingual"
  | .PCp852 => "PCp852"
  | .PC8CodePage437 => "PC8CodePage437"
  | .PC8DanishNorwegian => "PC8DanishNorwegian"
  | .PC862LatinHebrew => "PC862LatinHebrew"
  | .PC8Turkish => "PC8Turkish"
  | .IBMSymbols => "IBMSymbols"
  | .IBMThai => "IBMThai"
  | .HPLegal => "HPLegal"
  | .HPPiFont => "HPPiFont"
  | .HPMath8 => "HPMath8"
  | .HPPSMath => "HPPSMath"
  | .HPDesktop => "HPDesktop"
  | .VenturaMath => "VenturaMath"
  | .MicrosoftPublishing => "MicrosoftPublishing"
  | .Windows31J => "Windows31J"
  | .GB2312 => "GB2312"
  | .Big5 => "Big5"
  | .Macintosh => "Macintosh"
  | .IBM037 => "IBM037"
  | .IBM038 => "IBM038"
  | .IBM273 => "IBM273"
  | .IBM274 => "IBM274"
  | .IBM275 => "IBM275"
  | .IBM277 => "IBM277"
  | .IBM278 => "IBM278"
  | .IBM280 => "IBM280"
  | .IBM281 => "IBM281"
  | .IBM284 => "IBM284"
  | .IBM285 => "IBM285"
  | .IBM290 => "IBM290"
  | .IBM297 => "IBM297"
  | .IBM420 => "IBM420"
  | .IBM423 => "IBM423"
  | .IBM424 => "IBM424"
  | .IBM500 => "IBM500"
  | .IBM851 => "IBM851"
  | .IBM855 => "IBM855"
  | .IBM857 => "IBM857"
  | .IBM860 => "IBM860"
  | .IBM861 => "IBM861"
  | .IBM863 => "IBM863"
  | .IBM864 => "IBM864"
  | .IBM865 => "IBM865"
  | .IBM868 => "IBM868"
  | .IBM869 => "IBM869"
  | .IBM870 => "IBM870"
  | .IBM871 => "IBM871"
  | .IBM880 => "IBM880"
  | .IBM891 => "IBM891"
  | .IBM903 => "IBM903"
  | .IBM904 => "IBM904"
  | .IBM905 => "IBM905"
  | .IBM918 => "IBM918"
  | .IBM1026 => "IBM1026"
  | .IBMEBCDICATDE => "IBMEBCDICATDE"
  | .EBCDICATDEA => "EBCDICATDEA"
  | .EBCDICCAFR => "EBCDICCAFR"
  | .EBCDICDKNO => "EBCDICDKNO"
  | .EBCDICDKNOA => "EBCDICDKNOA"
  | .EBCDICFISE => "EBCDICFISE"
  | .EBCDICFISEA => "EBCDICFISEA"
  | .EBCDICFR => "EBCDICFR"
  | .EBCDICIT => "EBCDICIT"
  | .EBCDICPT => "EBCDICPT"
  | .EBCDICES => "EBCDICES"
  | .EBCDICESA => "EBCDICESA"
  | .EBCDICESS => "EBCDICESS"
  | .EBCDICUK => "EBCDICUK"
  | .EBCDICUS => "EBCDICUS"
  | .Unknown8BiT => "Unknown8BiT"
  | .Mnemonic => "Mnemonic"
  | .Mnem => "Mnem"
  | .VISCII => "VISCII"
  | .VIQR => "VIQR"
  | .KOI8R => "KOI8R"
  | .HZGB2312 => "HZGB2312"
  | .IBM866 => "IBM866"
  | .PC775Baltic => "PC775Baltic"
  | .KOI8U => "KOI8U"
  | .IBM00858 => "IBM00858"
  | .IBM00924 => "IBM00924"
  | .IBM01140 => "IBM01140"
  | .IBM01141 => "IBM01141"
  | .IBM01142 => "IBM01142"
  | .IBM01143 => "IBM01143"
  | .IBM01144 => "IBM01144"
  | .IBM01145 => "IBM01145"
  | .IBM01146 => "IBM01146"
  | .IBM01147 => "IBM01147"
  | .IBM01148 => "IBM01148"
  | .IBM01149 => "IBM01149"
  | .Big5HKSCS => "Big5HKSCS"
  | .IBM1047 => "IBM1047"
  | .PTCP154 => "PTCP154"
  | .Amiga1251 => "Amiga1251"
  | .KOI7switched => "KOI7switched"
  | .BRF => "BRF"
  | .TSCII => "TSCII"
  | .CP51932 => "CP51932"
  | .windows874 => "windows874"
  | .windows1250 => "windows1250"
  | .windows1251 => "windows1251"
  | .windows1252 => "windows1252"
  | .windows1253 => "windows1253"
  | .windows1254 => "windows1254"
  | .windows1255 => "windows1255"
  | .windows1256 => "windows1256"
  | .windows1257 => "windows1257"
  | .windows1258 => "windows1258"
  | .TIS620 => "TIS620"
  | .CP50220 => "CP50220"
/-- All enumerators, in the draft's order. -/
def all : List Id :=
  [ .other, .unknown, .ASCII, .ISOLatin1, .ISOLatin2, .ISOLatin3, .ISOLatin4, .ISOLatinCyrillic,
    .ISOLatinArabic, .ISOLatinGreek, .ISOLatinHebrew, .ISOLatin5, .ISOLatin6, .ISOTextComm, .HalfWidthKatakana, .JISEncoding,
    .ShiftJIS, .EUCPkdFmtJapanese, .EUCFixWidJapanese, .ISO4UnitedKingdom, .ISO11SwedishForNames, .ISO15Italian, .ISO17Spanish, .ISO21German,
    .ISO60DanishNorwegian, .ISO69French, .ISO10646UTF1, .ISO646basic1983, .INVARIANT, .ISO2IntlRefVersion, .NATSSEFI, .NATSSEFIADD,
    .ISO10Swedish, .KSC56011987, .ISO2022KR, .EUCKR, .ISO2022JP, .ISO2022JP2, .ISO13JISC6220jp, .ISO14JISC6220ro,
    .ISO16Portuguese, .ISO18Greek7Old, .ISO19LatinGreek, .ISO25French, .ISO27LatinGreek1, .ISO5427Cyrillic, .ISO42JISC62261978, .ISO47BSViewdata,
    .ISO49INIS, .ISO50INIS8, .ISO51INISCyrillic, .ISO54271981, .ISO5428Greek, .ISO57GB1988, .ISO58GB231280, .ISO61Norwegian2,
    .ISO70VideotexSupp1, .ISO84Portuguese2, .ISO85Spanish2, .ISO86Hungarian, .ISO87JISX0208, .ISO88Greek7, .ISO89ASMO449, .ISO90,
    .ISO91JISC62291984a, .ISO92JISC62991984b, .ISO93JIS62291984badd, .ISO94JIS62291984hand, .ISO95JIS62291984handadd, .ISO96JISC62291984kana, .ISO2033, .ISO99NAPLPS,
    .ISO102T617bit, .ISO103T618bit, .ISO111ECMACyrillic, .ISO121Canadian1, .ISO122Canadian2, .ISO123CSAZ24341985gr, .ISO88596E, .ISO88596I,
    .ISO128T101G2, .ISO88598E, .ISO88598I, .ISO139CSN369103, .ISO141JUSIB1002, .ISO143IECP271, .ISO146Serbian, .ISO147Macedonian,
    .ISO150, .ISO151Cuba, .ISO6937Add, .ISO153GOST1976874, .ISO8859Supp, .ISO10367Box, .ISO158Lap, .ISO159JISX02121990,
    .ISO646Danish, .USDK, .DKUS, .KSC5636, .Unicode11UTF7, .ISO2022CN, .ISO2022CNEXT, .UTF8,
    .ISO885913, .ISO885914, .ISO885915, .ISO885916, .GBK, .GB18030, .OSDEBCDICDF0415, .OSDEBCDICDF03IRV,
    .OSDEBCDICDF041, .ISO115481, .KZ1048, .UCS2, .UCS4, .UnicodeASCII, .UnicodeLatin1, .UnicodeJapanese,
    .UnicodeIBM1261, .UnicodeIBM1268, .UnicodeIBM1276, .UnicodeIBM1264, .UnicodeIBM1265, .Unicode11, .SCSU, .UTF7,
    .UTF16BE, .UTF16LE, .UTF16, .CESU8, .UTF32, .UTF32BE, .UTF32LE, .BOCU1,
    .UTF7IMAP, .Windows30Latin1, .Windows31Latin1, .Windows31Latin2, .Windows31Latin5, .HPRoman8, .AdobeStandardEncoding, .VenturaUS,
    .VenturaInternational, .DECMCS, .PC850Multilingual, .PCp852, .PC8CodePage437, .PC8DanishNorwegian, .PC862LatinHebrew, .PC8Turkish,
    .IBMSymbols, .IBMThai, .HPLegal, .HPPiFont, .HPMath8, .HPPSMath, .HPDesktop, .VenturaMath,
    .MicrosoftPublishing, .Windows31J, .GB2312, .Big5, .Macintosh, .IBM037, .IBM038, .IBM273,
    .IBM274, .IBM275, .IBM277, .IBM278, .IBM280, .IBM281, .IBM284, .IBM285,
    .IBM290, .IBM297, .IBM420, .IBM423, .IBM424, .IBM500, .IBM851, .IBM855,
    .IBM857, .IBM860, .IBM861, .IBM863, .IBM864, .IBM865, .IBM868, .IBM869,
    .IBM870, .IBM871, .IBM880, .IBM891, .IBM903, .IBM904, .IBM905, .IBM918,
    .IBM1026, .IBMEBCDICATDE, .EBCDICATDEA, .EBCDICCAFR, .EBCDICDKNO, .EBCDICDKNOA, .EBCDICFISE, .EBCDICFISEA,
    .EBCDICFR, .EBCDICIT, .EBCDICPT, .EBCDICES, .EBCDICESA, .EBCDICESS, .EBCDICUK, .EBCDICUS,
    .Unknown8BiT, .Mnemonic, .Mnem, .VISCII, .VIQR, .KOI8R, .HZGB2312, .IBM866,
    .PC775Baltic, .KOI8U, .IBM00858, .IBM00924, .IBM01140, .IBM01141, .IBM01142, .IBM01143,
    .IBM01144, .IBM01145, .IBM01146, .IBM01147, .IBM01148, .IBM01149, .Big5HKSCS, .IBM1047,
    .PTCP154, .Amiga1251, .KOI7switched, .BRF, .TSCII, .CP51932, .windows874, .windows1250,
    .windows1251, .windows1252, .windows1253, .windows1254, .windows1255, .windows1256, .windows1257, .windows1258,
    .TIS620, .CP50220 ]

set_option maxRecDepth 8000

-- The table is exactly `all` paired with names and values.
#guard idTable == all.map fun a => (nameOf a, toMIB a)

theorem all_nodup : all.Nodup := by decide

/-- Every enumerator is in the list. -/
theorem mem_all (i : Id) : i ∈ all := by
  cases i <;> decide

/-- [text.encoding.general]/2: the MIB values 33 (NATS-DANO) and 34
(NATS-DANO-ADD) have no enumerator. -/
theorem no_nats_dano : ofMIB 33 = none ∧ ofMIB 34 = none := by decide

end Id

end CppStd.Text.Part03
